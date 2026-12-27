"""Finite comparison oracles for the examples. Separate from the production algorithms."""
from pathlib import Path
import sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
import extremal as a
from itertools import combinations, permutations, product
from math import comb, factorial, prod
from collections import Counter
import json


def remap(edges,f):
    return frozenset(tuple(sorted((f[u],f[v]))) for u,v in edges)


def oracle(n):
    """Direct tests on G: no complements, profiles, cut, Burnside or JDM."""
    potential = tuple(combinations(range(n),2))
    best = -1
    winners = []
    for b in product((0,1),repeat=len(potential)):
        G = frozenset(e for e,z in zip(potential,b) if z)
        degrees = [sum(v in e for e in G) for v in range(n)]
        if any(degrees[x]==degrees[y] for x,y in G):
            continue
        if len(G)>best:
            winners,best = [],len(G)
        if len(G)==best:
            winners.append(G)
    def canonical(G):
        # Only for the independent n <= 5 control.
        return min(tuple(sorted(remap(G,f))) for f in permutations(range(n)))
    return best,{G:canonical(G) for G in winners}


def small(n):
    assert n in (3,4,5)
    M,ref = oracle(n)
    allpairs = frozenset(combinations(range(n),2))
    direct = {allpairs-G:tag for G,tag in ref.items()}
    b = a.budget(n)
    assert b.I == len(allpairs)-M
    unlabeled = len(set(direct.values()))
    assert a.unlabeled(n) == unlabeled
    output = dict(n=n, tested=2**len(allpairs), maximum=M, I=b.I, labeled=len(ref),
                  unlabeled=unlabeled, orbit_sizes=sorted(Counter(ref.values()).values()))
    numerical = list(a.profiles(b))
    assert len(set(p.s for p in numerical))==len(numerical)
    fixed_labels = {}
    details = []
    labeled = 0
    for p in numerical:
        idx = a.IndexedRealizations(p)
        sizes = p.s
        active = p.active()
        labeled += factorial(n)//prod(factorial(z) for z in sizes)*idx.total
        observed_types = set()
        for k in range(idx.total):
            H = idx.unrank(k)
            assert idx.rank(H)==k and H in direct
            assert (p.s,k) not in fixed_labels
            fixed_labels[p.s,k] = H
            observed_types.add(direct[H])
        assert len(observed_types)==a.count(active)
        details.append(dict(s=sizes, q=p.q, v=p.v, u=p.u, F=p.F,
                            fixed_classes=idx.total, orbits=a.count(active)))
    assert labeled==len(ref)
    recovered=set()
    for H in direct:
        p,k,f = a.encode(n,H)
        assert remap(H,f)==fixed_labels[p.s,k]
        recovered.add((p.s,k))
    assert recovered==set(fixed_labels)
    yes = no = 0
    for H,tag in direct.items():
        for K,other in direct.items():
            witness = a.isomorphism(n,H,K)
            assert (witness is not None)==(tag==other)
            if witness is not None:
                assert set(witness)==set(witness.values())==set(range(n))
                assert remap(H,witness)==K
                yes+=1
            else:
                no+=1
    assert a.summary(n)==dict(n=n,deleted=b.I,maximum=M,labeled=len(ref),unlabeled=unlabeled)
    output.update(profiles=details,ordered_isomorphic=yes,ordered_nonisomorphic=no)
    return output


def two_by_two():
    cells = ((0,1),(2,3))
    active = ((1,2,1),(2,2,1))   # class ids here are colors, not original degrees
    E = frozenset(product(*cells))
    two = [frozenset(C) for C in combinations(sorted(E),2)]
    legal = [H for H in two if all(sum(x in e for e in H)==1 for x in range(4))]
    row = frozenset(((0,2),(0,3)))
    assert len(two)==6 and len(legal)==2 and row in two and row not in legal
    types = {(0,1):(1,1),(1,0):(2,)}
    results = []
    fixed_by_type = {t:(w,f) for t,w,f in a.type_terms(active)}
    orbits = set()
    full = []
    for left,right in product(types,repeat=2):
        f = left+tuple(2+i for i in right)
        full.append(f)
        t = (types[left],types[right])
        direct = sum(remap(H,f)==H for H in legal)
        assert fixed_by_type[t]==(1,direct)
        cycles = set()
        for e in E:
            S = {e}
            while True:
                more = set(remap(S,f))-S
                if not more:
                    break
                S.update(more)
            cycles.add(tuple(sorted(S)))
        if t==((2,),(2,)):
            assert set(map(frozenset,cycles))==set(legal)
        results.append(dict(types=t,multiplicity=1,fixed=direct,edge_orbits=sorted(cycles)))
    for H in legal:
        orbits.add(min(tuple(sorted(remap(H,f))) for f in full))
    assert [r['fixed'] for r in results] == [2,0,0,2]
    mass = sum(w*f for w,f in fixed_by_type.values())
    assert mass==4 and len(orbits)==a.count(active)==1
    assert mass!=len(orbits) and mass!=16*len(orbits)
    assert results[0]['fixed']!=4*len(orbits)
    assert sum(r['fixed'] for r in results[:-1])!=4*len(orbits)
    return dict(terms=results,legal=len(legal),total_only=len(two),row_rejected=True,
                numerator=mass,order=4,direct_orbits=len(orbits),
                only_identity_over_order='1/2',double_division='1/4',no_division=mass)


def joined():
    P=((0,1),(2,3),(4,5))
    same=frozenset(((0,2),(1,3),(2,4),(3,5)))
    flip=frozenset(((0,2),(1,3),(2,5),(3,4)))
    L=((0,0),(1,1),(2,2),(3,3))
    R=((2,3),(3,2),(4,4),(5,5))
    assert remap({(0,2),(1,3)},dict(L))=={(0,2),(1,3)}
    assert remap({(2,4),(3,5)},dict(R))=={(2,5),(3,4)}
    assert a.simultaneous_map(P,P,same,flip,L+R) is None
    global_f = a.simultaneous_map(P,P,same,flip)
    assert global_f is not None and remap(same,global_f)==flip
    # Each block can be matched, but no global map for these new arrays.
    T=((0,),(1,2),(3,))
    X={(0,1),(1,3)}
    Y={(0,1),(2,3)}
    assert a.simultaneous_map(T,T,{(0,1)},{(0,1)}) is not None
    assert a.simultaneous_map(T,T,{(1,3)},{(2,3)}) is not None
    assert a.simultaneous_map(T,T,X,Y) is None
    return dict(conflicting_pair_rejected=True,alternative_global=global_f,
                incompatible_blocks_rejected=True)


def epsilon():
    b=a.budget(9)
    assert (b.h,b.D,b.B,b.q0,b.eps,b.I,b.c)==(4,1,17,1,1,10,2)
    wrong=(b.B+b.q0+1)//2
    # Only a budget control here: do not enumerate any graphs on 9 points.
    assert wrong!=b.I and 2*wrong-b.B==b.q0 and a.cut(4,3,(1,0,0))==2
    return dict(n=b.n,h=b.h,B=b.B,q0=b.q0,eps=b.eps,I=b.I,omitted=wrong,alarm=True)


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    for n in (3,4,5):
        print(json.dumps(small(n),sort_keys=True))
    for fn in (epsilon,two_by_two,joined):
        print(json.dumps({fn.__name__:fn()},sort_keys=True))
    print('PASS')
