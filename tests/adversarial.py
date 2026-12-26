"""Independent finite checks for the exchange, decomposition and boundary arguments.
Run with Python 3.10+ and assertions enabled. No project imports or solvers.
"""
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, permutations
import json
from random import Random

if not __debug__:
    raise RuntimeError("Run without -O.")
stats = Counter()
rng = Random(37434)

def span(s):
    return frozenset(range(min(s), max(s)+1))

def cuts(n):
    return [frozenset(range(i,j+1)) for i in range(1,n) for j in range(i,n)]

def hits(a,c):
    return bool(a & c and a-c)

@lru_cache(maxsize=120000)
def adjacent(a,b):
    if a & b:
        return True
    return any(min(x,y) < u < max(x,y) and (z<x or y<z)
               for x,y in combinations(sorted(a),2) for u in b for z in b)

def components(seq, connected):
    rest=list(seq)
    while rest:
        comp=[rest.pop()]
        for a in comp:
            add=[b for b in rest if connected(a,b)]
            for b in add:
                comp.append(b)
                rest.remove(b)
        yield comp

def pts(z):
    return frozenset().union(*z)

def lift_cycles():
    # Test every choice of the two leaving arcs in disjoint alternating cycles.
    for n in range(4,9):
        full=frozenset(range(n))
        for k in range(2,n-1):
            for part in combinations(range(1,n),k-1):
                a=frozenset((0,*part))
                b=full-a
                if not adjacent(a,b):
                    continue
                for pa in permutations(sorted(a-{0})):
                    ca=(0,)+pa
                    for pb in permutations(sorted(b-{min(b)})):
                        cb=(min(b),)+pb
                        edges=dict(zip(ca,ca[1:]+ca[:1]))
                        edges.update(zip(cb,cb[1:]+cb[:1]))
                        stats['alternating_cycle_pairs']+=1
                        first=[u for u in a & span(b) if edges[u] not in span(b)]
                        assert first
                        for u in first:
                            v=edges[u]
                            segment=span([u,v])
                            second=[x for x in b & segment if edges[x] not in segment]
                            assert second
                            for x in second:
                                y=edges[x]
                                assert v<x<u<y or y<u<x<v
                                modified={**edges,u:y,x:v}
                                cur,visited=0,set()
                                while cur not in visited:
                                    visited.add(cur)
                                    cur=modified[cur]
                                assert cur==0 and visited==full
                                for c in cuts(n):
                                    if v in c and x not in c:
                                        assert u not in c
                                    if y in c and u not in c:
                                        assert x not in c
                                stats['tail_exchanges']+=1

def trees(seq):
    if not seq:
        yield None,{}
    for i,v in enumerate(seq):
        for a,left in trees(seq[:i]):
            for b,right in trees(seq[i+1:]):
                yield v,{**left,**right,**{u:v for u in [a,b] if u is not None}}

def data(n,p):
    term=set(p)|{0}
    def path(v):
        while v:
            yield v
            v=p[v]
        yield 0
    ancestors={v:tuple(path(v)) for v in term}
    # Compute owners by literally walking from the root to each terminal in a cut.
    own=defaultdict(list)
    for c in cuts(n):
        if not term & c:
            continue
        first={next(u for u in reversed(ancestors[t]) if u in c) for t in term & c}
        assert len(first)==1
        own[first.pop()].append(c)
    bounds={v:pts(own[v]) for v in p}
    bounds[0]=frozenset(range(n))
    def root(s):
        return max((v for v in term if s<=bounds[v]),key=lambda v:len(ancestors[v]))
    return own,bounds,root

def decompose(n,p,z,own,bounds):
    # Extract a shortest chain from a leftmost to a rightmost point.
    left=list(sorted(z,key=lambda a:tuple(sorted(a))))
    chains=[]
    while left:
        s=min(map(min,left))
        seq=[max((a for a in left if min(a)==s),key=max)]
        while True:
            c=max((a for a in left if min(a)<=max(seq[-1])),key=max)
            if max(c)<=max(seq[-1]):
                break
            seq.append(c)
        for a in seq:
            left.remove(a)
        for i,a in enumerate(seq):
            if i:
                assert adjacent(seq[i-1],a)
            assert all(span(a).isdisjoint(span(b)) for b in seq[:max(0,i-1)])
        chains.append(seq)
    k=len(chains)
    point=[pts(x) for x in chains]
    hull=[span(x) for x in point]
    touch=set()
    for i,j in combinations(range(k),2):
        assert hull[j]<=hull[i] or hull[j].isdisjoint(hull[i])
        t=any(adjacent(a,b) for a in chains[i] for b in chains[j])
        assert t==bool(point[i]&hull[j])
        if t:
            touch.add((i,j))
        if hull[i]==hull[j]:
            stats['equal_span_pairs']+=1
    parent={}
    owner={}
    for v in p:
        options={}
        for j in reversed(range(k)):
            if v in point[j]:
                options[j]=(j,)
            if j not in options:
                continue
            for i in range(j):
                if (i,j) in touch:
                    trial=options[j]+(i,)
                    if i not in options or len(trial)<len(options[i]):
                        options[i]=trial
        end=max(i for i in options if point[i]-bounds[v])
        route=options[end]
        stats['witness_paths']+=1
        stats['trivial_paths']+=int(len(route)==1)
        stats['long_paths']+=int(len(route)>=3)
        for j,i in zip(route,route[1:]):
            assert j not in parent and v in hull[j] and hull[j]<=bounds[v]
            parent[j]=i
            owner[j]=v
    label={}
    for j in sorted(parent):
        i=parent[j]
        val=0 if i not in parent else label[owner[i]]+int(owner[j]!=owner[i])
        assert label.setdefault(owner[j],val)==val
    stats['max_label']=max(stats['max_label'],max(label.values(),default=-1))
    stats['covers']+=1
    stats['labels_above_zero']+=int(any(label.values()))
    weights={v:(3*v+len(z))%11 for v in p}
    allcuts=cuts(n)
    # For each modulus test every residue, including choices of high weight.
    for q in [1,2,3]:
        prices=[]
        for r in range(q):
            bad={v for v in label if label[v]%q==r}
            prices.append(sum(weights[v] for v in bad))
            block={}
            for i in range(k):
                block[i]=block[parent[i]] if i in parent and owner[i] not in bad else i
            covered=set()
            for h in set(block.values()):
                nodes=[i for i in range(k) if block[i]==h]
                group=[a for i in nodes for a in chains[i]]
                for v in p:
                    if all(any(hits(a,c) for a in group) for c in own[v]):
                        covered.add(v)
                for c in allcuts:
                    assert all(0 not in hull[i] for i in nodes if i!=h)
                    if any(c&hull[i] and c-hull[i] and hull[i]-c for i in nodes if i!=h):
                        continue
                    active=[i for i in nodes if any(hits(a,c) for a in chains[i])]
                    if h in active and 0 in hull[h] and not c<=hull[h]:
                        assert active==[h]
                        stats['root_span_exceptions']+=1
                    if len(active)>1:
                        assert all(c<=hull[i] for i in active)
                        v=max(active)
                        up=set()
                        while v!=h:
                            v=parent[v]
                            up.add(v)
                        assert set(active[:-1])<=up
                    assert len(active)<=q and sum(hits(a,c) for a in group)<=4*q
                    stats['compatible_cut_checks']+=1
            assert set(p)-bad<=covered
            stats['residue_partitions']+=1
            stats['nontrivial_width_tests']+=int(len(z)>4*q and q>=2)
        assert min(prices)*q<=sum(weights.values())

def direct(j,z,root):
    # Keep all identities while forming connected components from scratch.
    groups=[]
    penalty=0
    for g in components([a for a in z if a&j],adjacent):
        u=pts(g)
        b=frozenset(a for a in g if a-j)
        w=root(u)
        if b:
            groups.append((b,min(u),max(u),w in u))
        elif w in u:
            penalty+=1<<w
    return frozenset(groups),penalty

def combine(j,s1,s2,root):
    out=[]
    charge=0
    def link(a,b):
        return any(adjacent(x,y) for x in a[0] for y in b[0])
    for g in components([*s1,*s2],link):
        b=frozenset(a for t in g for a in t[0] if a-j)
        lo,hi=min(t[1] for t in g),max(t[2] for t in g)
        w=root({lo,hi})
        seen=any(t[3] and root({t[1],t[2]})==w for t in g)
        if b:
            out.append((b,lo,hi,seen))
        elif seen:
            charge+=1<<w
    return frozenset(out),charge

def audit(n,p,z,full):
    own,bounds,root=data(n,p)
    dropped={v for v in p if all(any(hits(a,c) for a in z) for c in own[v])}
    formula=set()
    for g in components(z,adjacent):
        u=pts(g)
        formula.update((u & set(p))-{root(u)})
    assert formula==dropped
    stats['deletion_tests']+=1
    if dropped==set(p):
        decompose(n,p,z,own,bounds)
    if full:
        states={j:direct(j,z,root) for j in cuts(n)}
        for j,(s,c) in states.items():
            for m in range(min(j),max(j)):
                i=frozenset(range(min(j),m+1))
                l,x=states[i]
                r,y=states[j-i]
                assert combine(j,l,r,root)==(s,c-x-y)
                stats['boundary_merges']+=1

def main():
    lift_cycles()
    universe=[frozenset(c) for k in range(2,5) for c in combinations(range(4),k)]
    for k in range(1,4):
        for labels in combinations(range(1,4),k):
            for v,edges in trees(labels):
                p={v:0,**edges}
                for mask in range(1<<len(universe)):
                    audit(4,p,[a for j,a in enumerate(universe) if mask>>j&1],True)
    stats['four_vertex_cases']=stats['deletion_tests']
    # Deeply nested spans with equal endpoints and long sequences of labels.
    for n in range(5,21):
        p={v:v-1 for v in range(1,n)}
        family=[frozenset({i,n-1}) for i in range(n-1)]
        audit(n,p,family,False)
    for trial in range(1100):
        n=rng.randrange(5,16)
        def rand_tree(seq,base):
            if not seq:
                return {}
            v=rng.choice(seq)
            return {v:base,**rand_tree([i for i in seq if i<v],v),
                    **rand_tree([i for i in seq if i>v],v)}
        p=rand_tree(sorted(rng.sample(range(1,n),rng.randrange(1,n))),0)
        fam={frozenset(rng.sample(range(n),rng.randrange(2,min(5,n)+1))) for _ in range(rng.randrange(1,2*n+1))}
        if trial%2:
            for v in p:
                fam.add(frozenset({v,rng.randrange(v)}))
        audit(n,p,sorted(fam,key=lambda a:tuple(sorted(a))),trial<180)
    # A missing root flag identifies partial solutions with different closing costs.
    _,_,top=data(4,{2:0,1:2,3:2})
    small=[frozenset([1,3])]
    big=small+[frozenset([1,2])]
    a,b=[next(iter(direct({1,2},z,top)[0])) for z in (small,big)]
    assert a[:-1]==b[:-1] and a[-1]!=b[-1]
    assert [direct({1,2,3},z,top)[1] for z in (small,big)]==[0,4]
    stats['missing_flag_counterexamples']=1
    assert stats['labels_above_zero'] and stats['nontrivial_width_tests']
    print(json.dumps(dict(status='PASS',seed=37434,**stats),indent=2,sort_keys=True))

if __name__=='__main__':
    main()
