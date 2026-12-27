"""Retest the same two- and three-color controls with the binary index.

Only the small interfaces are enumerated here. They do not add graph orders
to the original task. The middle class receives a single common permutation.
"""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from itertools import combinations,product
from controls import remap
import extremal as a
import json


def check(requirements):
    k=len(requirements)
    P=tuple((2*i,2*i+1) for i in range(k))
    colors=tuple((i+1,2,d) for i,d in enumerate(requirements))
    # Only consecutive blocks are used. For (1,2,1), total demand on the
    # outer classes equals total middle demand, so no outer edge is possible.
    edges=tuple(e for i in range(k-1) for e in product(P[i],P[i+1]))
    D=[d for v in requirements for d in (v,v)]
    legal=[]
    for E in combinations(edges,sum(D)//2):
        if all(sum(v in e for e in E)==d for v,d in enumerate(D)):
            legal.append(frozenset(E))
    idx=a.CrossIndex(colors,P)
    assert idx.total==len(legal)
    ordered=sorted(legal,key=lambda H: tuple(e in H for e in sorted(edges)))
    for i,H in enumerate(ordered):
        assert idx.unrank(i)==H and idx.rank(H)==i
    for i in (-1,len(ordered)):
        try:
            idx.unrank(i)
        except IndexError:
            pass
        else:
            raise AssertionError('invalid index accepted')
    try:
        idx.rank({(0,2),(0,3)})
    except ValueError:
        pass
    else:
        raise AssertionError('two edges in one row accepted')
    perms={}
    for flips in product((0,1),repeat=k):
        typ=tuple((2,) if bit else (1,1) for bit in flips)
        perms[typ]=tuple(i^flips[i//2] for i in range(2*k))
    rows=[]
    for types,w,c in a.type_terms(colors):
        f=perms[types]
        true=sum(remap(E,f)==E for E in legal)
        assert w==1 and c==true
        rows.append((types,w,c))
    assert len(rows)==len(perms)
    classes={H:min(tuple(sorted(remap(H,f))) for f in perms.values()) for H in legal}
    assert len(set(classes.values()))==a.count(colors)
    for H,K in product(legal,repeat=2):
        witness=a.simultaneous_map(P,P,H,K)
        assert (witness is not None)==(classes[H]==classes[K])
        if witness is not None:
            assert remap(H,witness)==K
    print(json.dumps(dict(d=requirements,valid=len(legal),types=rows,ranked=len(ordered),
                         direct_orbits=len(set(classes.values())),pairs=len(legal)**2)))
if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    check((1,1))
    check((1,2,1))
    print('PASS')
