"""Additional examples in the paper and controls for unequal cycle lengths."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
import extremal as e
from itertools import combinations
assert e.count(())==1
assert e.count(((2,1,1),))==0
p=[r for r in e.profiles(e.budget(8)) if r.v==2]
assert len(p)==2 and [(r.F,e.count(r.active())) for r in p]==[(2,1),(2,0)]
assert [e.IndexedRealizations(r).total for r in p]==[1,0]
assert e.budget(9).I==10 and e.budget(9).eps==1
P=((0,1),(2,3),(4,5))
E={(0,2),(1,3),(2,4),(3,5),(0,4),(1,5)}
F=E-{(0,4),(1,5)}|{(0,5),(1,4)}
assert e.simultaneous_map(P,P,E,F) is None
A=((4,2,2),(5,4,1))
for types,w,f in e.type_terms(A):
 def cycles(shape,off):
  r={}
  for k in shape:
   for j in range(k):r[off+j]=off+(j+1)%k
   off+=k
  return r
 s=cycles(types[0],0)|cycles(types[1],2)
 configurations=[]
 for p in combinations(range(2,6),2):
  edges={(int(j not in p),j) for j in range(2,6)}
  configurations.append(edges)
 assert f==sum({(s[x],s[y]) for x,y in edges}==edges for edges in configurations)
assert e.count(A)==1
print("PASS empty and singleton classes, n=8 and n=9, triangles versus cycle, all 2 by 4 types")
