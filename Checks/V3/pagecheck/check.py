"""Deterministic finite consistency checks for the pen2 snapshot. Python 3, standard library.
These checks exercise the mathematical interfaces, not an implementation of Sections 5 or 6.
"""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations_with_replacement, product
from json import dumps

stats = Counter()

def run_waves(H, rows, probe):
    """rows is a list of y labels, one per ordered header. Results go back by index."""
    B = H*H
    L = H.bit_length()
    prices = [1]*len(rows)
    answers = {}
    paid = 0
    requests = Counter()
    for _ in range(5*L):
        groups = defaultdict(list)
        spent = 0
        for i,y in enumerate(rows):
            if i in answers:
                continue
            h = prices[i]
            groups[y,h].append(i)
            spent += h
            if spent >= 1+B//L:
                break
        if not groups:
            break
        paid += spent
        assert spent <= 1+B//L+H
        # Deliberately permute the order of requests and the order within each group.
        for (y,h),indices in reversed(list(groups.items())):
            requests[y] += 1
            assert len(indices) <= H
            for i in reversed(indices):
                ans = probe(i,h)
                if ans is not None:
                    count, payload = ans
                    assert 1 <= count <= h
                    answers[i] = (count,payload)
                elif h == H:
                    answers[i] = (H,None)
                else:
                    prices[i] *= 2
    assert paid <= 15*B and max(requests.values(),default=0) <= 5*L*L
    if len(answers) < len(rows):
        stats['waves_leaving_unresolved_suffix'] += 1
    segment = []
    total = 0
    for i in range(len(rows)):
        t,payload = answers[i]
        segment.append(payload)
        total += t
        if total >= B:
            break
    assert total < B+H and sum(e is None for e in segment) <= H
    return segment

def test_profiles():
    def test(H, q):
        actual = run_waves(H, [i//H for i in range(len(q))],
                           lambda i,h: (q[i],q[i]) if q[i] <= h else None)
        expected = []
        total = 0
        for count in q:
            expected.append(count if count <= H else None)
            total += min(count,H)
            if total >= H*H:
                break
        assert actual == expected
        stats['synthetic_profiles'] += 1
    for H,limit in ((2,8),(4,6),(8,5)):
        for width in range(limit+1):
            for q in product(range(1,H+2),repeat=width):
                test(H,q)
    for H in (4,8,16,64):
        for pattern in ([1],[H],[H+1],[1,H+1],[1,H//2+1,H,1,H+1,2,3]):
            test(H, (pattern*(4*H*H))[:4*H*H])

def fetch(boxes, k, H, tau):
    """Run the pruned-track dictionary recurrence, requesting rows by direct support."""
    B = H*H
    tables = {}
    # flag True means already greater, including the sentinel.
    for z,box in enumerate(boxes):
        tables[k,z,True] = [()]
        tables[k,z,False] = []
        for j in reversed(range(k)):
            for flag in (False, True):
                row = []
                for y in box[j]:
                    if not flag and (tau is None or y < tau[j]):
                        continue
                    new_flag = flag or y > tau[j]
                    row += [(y,)+tail for tail in tables[j+1,z,new_flag]]
                tables[j,z,flag] = sorted(set(row))[:H+1]
    start = tau is None
    root = [(z,start) for z in range(len(boxes)) if tables[0,z,start]]
    if not root:
        stats['empty_successors' if tau is not None else 'empty_initial'] += 1
        return []
    parents = [((),root)]
    blocks = {}
    for j in range(k):
        rows = []
        for prefix,states in parents:
            by_y = defaultdict(list)
            for z,flag in states:
                for y in boxes[z][j]:
                    if not flag and y < tau[j]:
                        continue
                    next_flag = flag or y > tau[j]
                    if tables[j+1,z,next_flag]:
                        by_y[y].append((z,next_flag))
            for y in sorted(by_y):
                rows.append((prefix+(y,),by_y[y]))
        def probe(i,h):
            union = Counter()
            for z,f in rows[i][1]:
                union.update(tables[j+1,z,f])
            if len(union)>h:
                return None
            return len(union),list(reversed(sorted(union.items())))
        seg = run_waves(H,[p[-1] for p,_ in rows],probe)
        kept = {p[:-1] for p,_ in rows[:len(seg)]}
        stats['deep_nodes_losing_all_children'] += len(parents)-len(kept)
        parents = []
        for row,entry in zip(rows,seg):
            if entry is None:
                parents.append(row)
            else:
                blocks[row[0]] = entry
        if not parents:
            break
    assert not parents
    selected = []
    # Sorting incomparable prefixes here represents the paper's ordered tree walk.
    for prefix in sorted(blocks):
        selected += [(prefix+tail,c) for tail,c in blocks[prefix]]
        if len(selected)>=B:
            break
    stats['cuts_inside_block'] += len(selected)>B
    assert len(selected)<B+H
    return sorted(selected)[:B]

def instance(boxes,k,H,all_boundaries=True):
    full = Counter(key for box in boxes for key in product(*box))
    ordered = sorted(full.items())
    B = H*H
    boundaries = [None]+(list(product((0,1),repeat=k)) if all_boundaries
                         else [x for x,c in ordered[B-1::B]])
    for boundary in boundaries:
        expected = [pair for pair in ordered if boundary is None or pair[0]>boundary][:B]
        observed = fetch(boxes,k,H,boundary)
        assert observed == expected, (boxes,k,H,boundary,observed,expected)
        stats['fetch_comparisons'] += 1
    if full and len(full)%B == 0:
        stats['last_page_full'] += 1
    stats['instances'] += 1

def test_fetch():
    choices = ((0,), (1,), (0,1))
    cubes = list(product(choices,repeat=3))
    for num in range(4):
        for boxes in combinations_with_replacement(cubes,num):
            instance(boxes,3,2)
    for k,H in ((4,2),(6,4),(8,8),(14,64)):
        cube = ((0,1),)*k
        peak = ((1,),)*k
        extra = ((2,),)+((0,),)*(k-1)
        for boxes in ((cube,),(cube,cube,cube,peak),(cube,cube,cube,peak,extra)):
            instance(boxes,k,H,False)

def test_signals():
    for counts in product(range(4),repeat=4):
        def moments(bit):
            return tuple(sum(c*bit[u]*u**t for u,c in enumerate(counts))
                         for t in range(3))
        C,I,J = moments((1,1,1,1))
        D = C*J-I*I
        for bits in product(range(2),repeat=4):
            c,i,j = moments(bits)
            S = (C-c)*j+c*(J-j)-2*i*(I-i)
            p1,p2,p3 = c*I-i*C, c*J-i*I, c*J-j*C
            assert S == sum(counts[u]*counts[v]*(u-v)**2 for u in range(4)
                            for v in range(u) if bits[u]!=bits[v])
            if D:
                assert (C*p2-I*p1,I*p2-J*p1,c*J-p3) == (D*c,D*i,C*j)
            else:
                assert (S,p1,p2,p3)==(0,0,0,0)
            stats['signal_checks'] += 1

def test_slot_duality():
    mod = 16  # exercise wraparound on purpose
    for packed in range(1<<10):
        # Four active columns in pivot order plus one inactive with zero reading.
        cols = [[j]+[i for i in range(j+1,4) if packed>>(i*(i-1)//2+j)&1]
                for j in range(4)]
        cols.append([i for i in range(4) if packed>>(6+i)&1])
        f = [0]*4
        weights = [15,9,7,11]
        for j in reversed(range(4)):
            f[j] = (f[j]+weights[j]-sum(f[u] for u in cols[j]))%mod
        assert [sum(f[u] for u in col)%mod for col in cols[:4]] == weights
        signals = [-7,5,4,-1,0]
        vals = [sum(a for a,col in zip(signals,cols) if u in col)%mod
                for u in range(4)]
        assert sum(x*y for x,y in zip(f,vals))%mod == sum(
            x*y for x,y in zip(weights,signals))%mod
        for j in range(4):
            a = (vals[j]+8)%mod-8
            assert a == signals[j]
            for u in cols[j]:
                vals[u] = (vals[u]-a)%mod
        assert not any(vals)
        stats['triangular_patterns'] += 1

def main():
    lam = Fraction(933500,65512)
    assert Fraction(57,2)-2*lam == Fraction(92,65512)>0
    assert (1<<65536)*35**169216 < (1<<933500)
    assert 4*(36*68+19)==9868
    test_profiles()
    test_fetch()
    test_signals()
    test_slot_duality()
    print(dumps(dict(stats),indent=2,sort_keys=True))

if __name__ == '__main__':
    main()
