"""Reduce a full imported environment, or replay the retained witness forest."""
from collections import Counter, defaultdict
import csv
from hashlib import sha256
import json
import lzma
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
TREE, OUT = map(Path, sys.argv[1:3])
SYM = "Silver.maxSourceLength"
checkout = TREE/"docs/evidence/line-input-667-20261219"


def table(filename):
    with (OUT/filename).open() as f:
        return list(csv.DictReader(f,delimiter="\t"))


def source_index():
    names = {}
    module = ""
    with lzma.open(HERE/"positions.tsv.xz","rt") as stream:
        for line in stream:
            m, name, _, _, _, _, row, col, _, _ = line.strip().split("\t")
            if module != m:
                module = m
                lines = (TREE/"proof"/(m.replace(".","/")+".lean")).read_text().split("\n")
            head = lines[int(row)][:int(col)]
            kind = re.findall(r"\b(theorem|def|abbrev|structure|inductive|instance|class|opaque|axiom)\b",head)
            if kind:
                names[name] = (int(row)+1,kind[-1])
    return names


def discover(children, roots):
    """One shortest witness per node, following reverse type and value references."""
    prev = {n:("-",0) for n in roots}
    todo = sorted(prev)
    for node in todo:
        for child in sorted(children.get(node,())):
            if child not in prev:
                prev[child] = node,prev[node][1]+1
                todo.append(child)
    return prev


def reduce_graph(path, seeds):
    parents = defaultdict(set)
    details = {}
    seen_direct = {}
    digest = sha256()
    with path.open("rb") as stream:
        for line in stream:
            digest.update(line)
            module,n,kind,typ,val = line.decode().rstrip("\n").split("\t")
            if n in details or " " in n:
                raise ValueError(("name",n))
            n = sys.intern(n)
            details[n] = sys.intern(module),sys.intern(kind)
            typ, val = typ.split(), val.split()
            for dep in typ+val:
                parents[sys.intern(dep)].add(n)
            if SYM in typ or SYM in val:
                seen_direct[n] = "type" if SYM in typ else "value"
    expected = json.loads((checkout/"lean-complete.json").read_bytes())["declarations"]
    absent = (set(parents) | set().union(*seeds)) - details.keys()
    if len(details) != expected or absent:
        raise ValueError((len(details),expected,len(absent),sorted(absent)[:12]))
    stats = dict(declarations=len(details), sha256=digest.hexdigest(),
                 reference_pairs=sum(map(len,parents.values())))
    indexed = source_index()
    seen = set()
    discrepancies = []
    with lzma.open(HERE/"positions.tsv.xz","rt") as stream:
        for row in stream:
            module, name, *_ = row.rstrip("\n").split("\t")
            if name in seen:
                raise ValueError(("duplicate index",name))
            seen.add(name)
            if name not in details or module != details[name][0]:
                discrepancies.append((module, name))
            elif name in indexed and indexed[name][1]=="theorem" and details[name][1]!="thm":
                discrepancies.append((module, name))
    stats["editor_entries"] = len(seen)
    stats["source_declarations"] = len(indexed)
    stats["named_theorems"] = sum(k=="theorem" for _,k in indexed.values())
    stats["index_mismatches"] = discrepancies
    (OUT/"environment.json").write_text(json.dumps(stats,indent=2,sort_keys=True)+"\n")
    trees = [discover(parents, roots) for roots in seeds]
    with lzma.open(OUT/"witnesses.tsv.xz","wt",preset=3) as f:
        print("module", "name", "kind", "direct", "symbol_via", "text_via", "binding_via", sep="\t",file=f)
        for n in sorted(set().union(*(set(t) for t in trees))):
            module,kind = details[n]
            print(module, n, kind, seen_direct.get(n,"-"),
                  *(t[n][0] if n in t else "." for t in trees),sep="\t",file=f)


def replay(path, seeds, direct):
    indexed = source_index()
    reached = [dict() for _ in seeds]
    data = {}
    with lzma.open(path,"rt") as f:
        next(f)
        for line in f:
            m,n,k,flag,*vias = line.rstrip("\n").split("\t")
            if n in data or len(vias)!=len(seeds):
                raise ValueError(n)
            data[n] = m,k,flag
            for tree, parent in zip(reached,vias):
                if parent != ".":
                    tree[n] = parent
    summary = {}
    for key,tree,roots in zip(("symbol","text","binding"),reached,seeds):
        if {n for n,p in tree.items() if p=="-"} != roots:
            raise ValueError(key)
        children = defaultdict(list)
        for n,p in tree.items():
            children[p].append(n)
        if set(discover(children,roots)) != set(tree):
            raise ValueError(("unreachable",key))
        named = [n for n in tree if n in indexed]
        summary[key] = dict(constants=len(tree),modules=len({data[n][0] for n in tree}),
                            source_declarations=len(named),named_theorems=sum(indexed[n][1]=="theorem" for n in named))
    rows = []
    hits = Counter()
    for n,(m,k,flag) in data.items():
        if (flag != "-") != (reached[0].get(n) == SYM):
            raise ValueError(("direct reference mismatch",n))
        if flag == "-":
            continue
        hits[k]+=1
        if n in indexed:
            row,kind = indexed[n]
            text = direct.get(n)
            rows.append((m,row,kind,n,flag,text["use"] if text else "-",text["location"] if text else "-"))
    with (OUT/"elaborated.tsv").open("w") as f:
        print("module","line","kind","name","occurs_in","text_use","text_location",sep="\t",file=f)
        for r in sorted(rows):
            print(*r,file=f,sep="\t")
    summary["immediate"] = dict(constants=sum(hits.values()),kinds=hits,source_declarations=len(rows),
                                named_theorems=Counter(r[4] for r in rows if r[2]=="theorem"),
                                named_theorems_without_text_symbol=Counter(r[4] for r in rows if r[2]=="theorem" and r[5]!="symbol"),
                                no_text_hit=sum(r[5]=="-" for r in rows))
    summary["reached_union"] = len(data)
    (OUT/"reach.json").write_text(json.dumps(summary,indent=2,sort_keys=True)+"\n")
    print(json.dumps(summary,indent=2,sort_keys=True))


direct = {r["declaration"]:r for r in table("lean.tsv")}
bound = {r["authoritative_declarations"] for r in table("bindings.tsv") if
         int(r["symbols"]) and r["authoritative_declarations"]!="-"}
seeds = [{SYM},set(direct),bound]
if len(sys.argv)>3:
    reduce_graph(Path(sys.argv[3]),seeds)
    replay(OUT/"witnesses.tsv.xz",seeds,direct)
else:
    replay(HERE/"witnesses.tsv.xz",seeds,direct)
