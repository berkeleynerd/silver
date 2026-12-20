"""Reach the non-leading delimiter counter from a complete Main input."""
from pathlib import Path
import json
import sys

import observe


def nested():
    key="after-add"
    prefix=observe.HEADER+"begin\n   if (1 + "
    suffix='1 = 2) then\n      Silver_IO.Put_Line ("x");\n   end if;\nend Main;\n'
    def text(n,closed):
        return prefix+"("*n+"1"+")"*closed+suffix[1:]
    base=len(text(0,0))
    for total in (4096,4265):
        n=(total-base)//2
        yield key+"-balanced",total,"main",text(n,n).ljust(total)
    for n in (0,1,4095,4096,4097,4098,4265-base):
        yield key,n,"main",text(n,0)


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    observe.fixtures=nested
    data=observe.run(Path(sys.argv[1]))
    Path(sys.argv[2]).write_text(json.dumps(data,indent=2)+"\n")
