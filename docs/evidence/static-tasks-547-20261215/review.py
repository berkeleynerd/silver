"""Independent #547 diagnostic on exactly three fixed probe fixtures."""
import argparse
from collections import Counter
from pathlib import Path
import json
import re

package, object_name, main = "Protected_Example", "Protected_Example.Counter", "Main"
root, instance = "protected_example", "protected_example__counter"
spec, body = root + ".ads", root + ".adb"
ceiling, nonterm, scalar = "VC_CEILING_PRIORITY_PROTOCOL", "VC_TASK_TERMINATION", "VC_RANGE_CHECK"
effects, aorte = "CLAIM_EFFECTS", "CLAIM_AORTE"
fixtures = {"pair": {"Producer": "Increment", "Consumer": "Decrement"},
            "single": {"Producer": "Increment"}, "shared": {"Producer": "Increment", "Other": "Increment"}}

def walk(x):
    if isinstance(x, list):
        yield x
        for y in x:
            yield from walk(y)

def inspect(case, calls, report):
    p = package + "."
    ops = list(dict.fromkeys(calls.values()))
    positions = {package:(1,9), object_name:(3,14)}
    positions.update({object_name+"."+n:(i+4,17) for i,n in enumerate(ops)})
    positions.update({p+n:(i+7+len(ops),9) for i,n in enumerate(calls)})
    source = case / "src"
    for n,(line,col) in positions.items():
        assert (source/spec).read_text().splitlines()[line-1][col-1:].startswith(n.split(".")[-1])
    for n,t in calls.items():
        assert re.search(r'task body '+n+r' is\s+begin\s+loop\s+Counter\.'+t+r';\s+end loop;\s+end '+n+';', (source/body).read_text())
    assert re.search(r'begin\s+null;\s+end Main;', (source/"main.adb").read_text())
    assert not (report/'main.gnat-json').exists()
    expected_proofs = [(object_name+"."+n, scalar, body, 7+i*6, 28, "range check proved") for i,n in enumerate(ops)]
    expected_claims = [(n,aorte,()) for n in (package,object_name)] + [(main,effects,())]
    for n in ops:
        expected_claims += [(object_name+"."+n,pred,()) for pred in (effects,aorte)]
    direct, locks, tasks = {root:[]}, {}, {}
    for n in ops:
        direct[instance+'T__'+n.lower()] = []
    for n,t in calls.items():
        o,callee = p+n, object_name+'.'+t
        for pred in (effects,aorte):
            deps = [(callee,effects)] + ([(callee,aorte)] if pred == aorte else [])
            expected_claims.append((o,pred,tuple(sorted(deps))))
        for rule,msg in ((ceiling,'ceiling priority protocol is respected for "'+object_name+'"'),(nonterm,'nontermination of task proved')):
            expected_proofs.append((o,rule,spec,*positions[o],msg))
        tid = root+'__'+n.lower()+'TK'
        tasks[tid] = tid[:-2]
        locks[tid] = instance+'T__'+t.lower()
        direct[tid] = [locks[tid]]
        doc = json.loads((report/(tid+'.gnat-json')).read_text())
        theory, = [k for k in doc['theory_declarations'] if k[0] == 'W_THEORY_DECLARATION' and k[4].lower() == tid.lower()+'__task_body']
        fn, = [d for d in theory[3] if d[0]=='W_FUNCTION_DECL' and d[3][3][3]=='def']
        def label(loc,rule):
            line,col = positions[o]
            assert loc[0]=='W_LOC_LABEL' and loc[3]==[spec,line] and loc[4][0]=='W_LABEL'
            labels = loc[4][3]
            assert 'vc:annotation' in labels and len(labels)==2
            assert any(re.fullmatch(r'GP_Check:\d+:'+rule+':'+re.escape(spec)+f':{line}:{col}',s) for s in labels)
            return loc[4][4]
        post = label(fn[7],nonterm)
        assert post[0]=='W_LITERAL' and post[3]==1
        assertion, = [v for v in walk(fn[9]) if v and v[0]=='W_ASSERT' and v[3][0]=='W_LOC_LABEL']
        check = label(assertion[3],ceiling)
        assert check[0]=='W_CALL' and check[3][3][3]=='<='
        assert [(a[3][3],a[3][5][4]) for a in check[4]]==[('last','System__priority')]*2
        targets = [v[5][4] for v in walk(fn[9]) if v and v[0]=='W_NAME' and v[5] and v[5][4].endswith('___program_fun')]
        assert [m.lower() for m in targets]==[locks[tid].lower()+'___program_fun']
    for i,n in enumerate(ops):
        oid = instance + 'T__' + n.lower()
        doc=json.loads((report/(oid+'.gnat-json')).read_text())
        theory, = [k for k in doc['theory_declarations'] if k[0]=='W_THEORY_DECLARATION' and k[4].lower()==oid.lower()+'__subprogram_def']
        fn, = [d for d in theory[3] if d[0]=='W_FUNCTION_DECL' and d[3][3][3]=='def']
        loc, = [v for v in walk(fn[9]) if v and v[0]=='W_LOC_LABEL' and v[4][0]=='W_LABEL' and 'vc:annotation' in v[4][3]]
        assert loc[3]==[body,7+6*i]
        assert any(re.fullmatch(r'GP_Check:\d+:'+scalar+':'+re.escape(body)+f':{7+6*i}:28',tag) for tag in loc[4][3])
    claims,proofs,spec_checksums = [],[],[]
    for unit in ('main',root):
        filename=unit+'~1.ali'
        ali=(report/filename).read_bytes()
        assert ali==(report/'phase1'/filename).read_bytes()
        rows=[line.split() for line in ali.decode().splitlines()]
        rows_for=lambda tag: [tuple(row[2:]) for row in rows if row[:2]==['GG',tag]]
        assert ['QQ','SPARKVERSION','FSF','16.1.0'] in rows
        spec_checksums += [r[3] for r in rows if r[:2]==['D',spec] and r[4]==root+'%s']
        calls_here=direct if unit==root else {'main':[]}
        assert sorted(rows_for('EK_DIRECT_CALLS'))==sorted((k,str(len(v)),*v) for k,v in calls_here.items())
        assert sorted(rows_for('EK_TASK_INSTANCE'))==(sorted((k,v,'1') for k,v in tasks.items()) if unit==root else [])
        assert sorted(rows_for('EK_LOCKING_CALL'))==(sorted((k,instance,v) for k,v in locks.items()) if unit==root else [])
        assert rows_for('EK_PROTECTED_INSTANCE')==([(instance,'DEFAULT_PRIO')] if unit==root else [])
        d=json.loads((report/(unit+'~1.spark')).read_text())
        assert d['progress']=='PROGRESS_PROOF' and d['stop_reason']=='STOP_REASON_NONE'
        assert all(d[k]==[] for k in ['flow','skip_proof','skip_flow_proof','warn_error','pragma_assume'])
        entities=d['entities']
        assert d['spark']=={k:'all' for k in entities}
        expected = positions if unit==root else {main:(2,11)}
        assert sorted(v['name'] for v in entities.values())==sorted(expected)
        for v in entities.values():
            l,c=expected[v['name']]
            assert v['sloc']==[dict(file=spec if unit==root else 'main.adb',line=l,column=c)]
        owner=lambda i: entities[f' {i}']['name']
        ref=lambda r:(owner(r['arg']),r['predicate'])
        for q in d['assumptions']:
            claims.append((*ref(q['claim']),tuple(sorted(ref(a) for a in q['assumptions']))))
        for r in d['proof']:
            assert r['severity']=='info' and r['how_proved']=='prover' and r['unproved_status']=={'status':'unknown'}
            assert all(r['check_'+k]==r[k] for k in ('file','line','col'))
            assert not {'suppressed','justification','justified','annot_kind','justif_msg'} & r.keys()
            proofs.append((owner(r['entity']),r['rule'],r['file'],r['line'],r['col'],r['message']['text']))
    assert len(spec_checksums)==2 and len(set(spec_checksums))==1
    assert Counter(claims)==Counter(expected_claims)
    assert Counter(proofs)==Counter(expected_proofs)
    run, = json.loads((report/'gnatprove.sarif').read_text())['runs']
    actual=[]
    for result in run['results']:
        location,=result['locations']
        phys=location['physicalLocation']
        uri=phys['artifactLocation']['uri']
        if uri not in (body,spec,'main.adb'): continue
        who, = location['logicalLocations']
        assert result['kind']=='pass' and result['level']=='none'
        actual.append((who['name'],result['ruleId'],uri,phys['region']['startLine'],phys['region']['startColumn'],result['message']['text']))
    assert Counter(actual)==Counter(proofs)
    total, = re.findall(r'^Total\s+.*$',(report/'gnatprove.out').read_text(),re.M)
    print(case.name,total)
    print('Raw bytes', {f.name:f.stat().st_size for f in sorted(report.glob('*~1.spark'))})
    print('Checked original calls, both ALI copies, declarations, ownership, claims, proof sites, SARIF and worker Why labels/operands/callees.')
    for row in sorted(claims):print(' ',row)
    for row in sorted(proofs):print(' ',row)

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("probe_root", type=Path)
    base = parser.parse_args().probe_root
    for name, calls in fixtures.items():
        case = base / "cases" / (name + "-production-io")
        reports = case / "out/obj/explore/application/gnatprove"
        entry, = (base / "launcher").glob(case.name + "-proof-*.json")
        event = json.loads(entry.read_text())
        assert event["returncode"] == 0
        print(event["run_id"])
        inspect(case, calls, reports)
