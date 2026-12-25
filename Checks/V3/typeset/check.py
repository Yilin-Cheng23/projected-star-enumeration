"""Independent finite checks for the paper. Run with python3 -B verify.py.

This small oracle uses explicit sets and integer operations. It does not
implement the fast product, instantiate the huge page, or measure delay.
"""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product
from math import comb
from random import Random

BIT = ("0", "1", "01")


def projection(catalog, tau):
    return Counter("".join(row) for box in catalog for row in product(*box)
                   if "".join(row) > tau)


def dictionary(box, tau, H):
    # For the sentinel we start greater, so equal states are immaterial.
    k = len(box)
    D = {(k, False): (), (k, True): ("",)}
    for i in reversed(range(k)):
        for ahead in (True, False):
            limit = "" if ahead or not tau else tau[i]
            D[i, ahead] = tuple(sorted({y + suffix for y in box[i] if y >= limit
                                        for suffix in D[i+1, ahead or y > limit]})[:H+1])
    return D


def waves(rows, H):
    B, L = H**2, H.bit_length()
    limit = 1 + B // L
    pending = {p: 1 for p in rows}
    done, charge, calls = {}, 0, Counter()
    for _ in range(5*L):
        if not pending:
            break
        groups, subtotal = defaultdict(list), 0
        for p, h in pending.items():
            groups[p[-1], h].append(p)
            subtotal += h
            if subtotal >= limit:
                break
        for (y, h), ps in groups.items():
            assert len(ps) <= H
            calls[y] += 1
            charge += len(ps) * h
            for p in ps:
                # Direct quota oracle. Only exact lists will reach a page.
                c = rows[p]
                if len(c) <= h or h == H:
                    del pending[p]
                    done[p] = c if len(c) <= h else None
                else:
                    pending[p] = h*2
    assert charge <= 15*B and max(calls.values(),default=0) <= 5*L*L
    total, keep = 0, {}
    for p in rows:
        assert p in done
        c = keep[p] = done[p]
        total += H if c is None else len(c)
        if total >= B:
            break
    assert total < B+H and sum(c is None for c in keep.values()) <= H
    return keep, charge


def fetch(catalog, tau="", H=2, stats=None):
    k = len(catalog[0]) if catalog else 0
    B = H**2
    D = [dictionary(box, tau, H) for box in catalog]
    parents = {"": list(range(len(catalog)))}
    blocks, bill = {}, []
    if stats is None:
        stats = Counter()
    truth = projection(catalog, tau)
    under = set()
    for i in range(k):
        if not parents:
            break
        T = defaultdict(list)
        for p, js in parents.items():
            for j in js:
                for y in catalog[j][i]:
                    v = p+y
                    if v >= tau[:i+1] and D[j][i+1, v > tau[:i+1]]:
                        T[v].append(j)
        rows = {}
        for v in sorted(T):
            assert len(T[v]) == len(set(T[v]))
            counts = Counter(u for j in T[v] for u in D[j][i+1, v > tau[:i+1]])
            for u, count in counts.items():
                if count < truth[v+u]:
                    under.add(v+u)
                    assert len(counts)>H
            rows[v] = counts
        keep, cost = waves(rows,H)
        bill.append(cost)
        if i:
            stats["lost_children"] += len(set(parents)-{p[:-1] for p in keep})
        parents = {}
        for p, reply in keep.items():
            if reply is None:
                parents[p] = T[p]
            else:
                # Adversarial order within blocks, including the last one.
                blocks[p] = [(p+u,reply[u]) for u in sorted(reply,reverse=True)]
        assert len(parents)<=H
    keys = []
    for p in sorted(blocks):
        keys.extend(blocks[p])
        if len(keys)>=B:
            break
    result = sorted(keys)[:B]
    assert len(keys)<B+H
    assert result == sorted(truth.items())[:B], (catalog,tau,result)
    stats["early_cut_incorrect"] += int(sorted(keys[:B]) != result)
    stats["undercounted_keys"] += len(under)
    stats["counts_restored_on_page"] += len(under.intersection(x for x,_ in result))
    stats["empty"] += int(not keys)
    stats["calls"] += 1
    return result, bill


def page_checks():
    boxes = list(product(BIT,repeat=3))
    boundaries = [""] + ["".join(x) for x in product("01",repeat=3)]
    stats = Counter()
    databases = 0
    for size in range(4):
        for instance in combinations_with_replacement(boxes, size):
            databases += 1
            for tau in boundaries:
                fetch(instance,tau,stats=stats)
    assert databases == 4060 and stats['calls'] == 36540
    print("H=2 binary catalogs", databases, dict(stats))
    base = [("0","01","0"),("01","0","0"),("1","1","01")]
    other = base[:2]+[("1","1","0")]
    assert sum(len(x) for box in base for x in box)==12
    page, prices = fetch(base)
    assert page == fetch(other)[0]==[("000",2),("010",1),("100",1),("110",1)]
    assert prices==[6,4] and fetch(base,"110")[0]==[("111",1)] and not fetch(other,"110")[0]
    print("Figure 1",page,"layer charges",prices,"successors 111 x 1 / END")
    regressions = Counter()
    fetch([("01",)*4],stats=regressions)
    assert regressions['lost_children'] == 2  # 1 at depth one, 01 at depth two
    assert fetch([("0","0123")],"02")[0]==[("03",1)]
    boxes38 = [("0",)+("01",)*12,("0",)+("1",)*12]
    assert sum(len(x) for box in boxes38 for x in box) == 38
    tails = Counter(u for b in boxes38 for u in dictionary(b,"",2048)[1,True])
    assert len(tails)==2050 and tails["1"*12]==1
    restored = fetch(boxes38,H=2048)[0]
    assert len(restored)==4096 and restored[-1]==("0"+"1"*12,2)
    print("Strict filter, childless deep prefix, 38 facts and provisional count 1 -> 2 passed")
    rng = Random(19)
    for h in (2,4,8,16,32,64,128,256):
        for _ in range(120):
            count = rng.randrange(1,6*h+1)
            rows = {str(i//6)+"."+str(i%6):range(rng.randint(1,2*h+1)) for i in range(count)}
            keep,_ = waves(rows,h)
            assert list(keep) == list(rows)[:len(keep)]
            total = sum(min(h,len(rows[p])) for p in keep)
            assert total>=h*h or len(keep)==count
            assert total-min(h,len(rows[next(reversed(keep))]))<h*h
    cases = 0
    for B, k, C in product((4,16,64),(2,3,6),(Fraction(1),Fraction(7,3))):
        chunk = -((-k*C)//1)
        for T in range(int(C*k*B)+1):
            left = T
            for j in range(1,B+1):
                left -= min(chunk,left)
                assert T-left == min(T,j*chunk)
            assert left==0
            cases += 1
    print("Independent wave samples",960,"slice schedules",cases)


def moments(counts):
    return tuple(sum(c*u**p for u,c in enumerate(counts)) for p in range(3))


def moment_checks():
    trials = 0
    for counts in product(range(4),repeat=5):
        C,I,J = moments(counts)
        D = C*J-I*I
        assert D == sum(counts[u]*counts[v]*(u-v)**2 for u,v in combinations(range(5),2))
        assert (D==0) == (sum(x>0 for x in counts)<=1)
        for t in range(32):
            trials+=1
            right = [c*((t>>u)&1) for u,c in enumerate(counts)]
            c,i,j = moments(right)
            p1,p2,p3 = c*I-i*C,c*J-i*I,c*J-j*C
            S = (C-c)*j+c*(J-j)-2*i*(I-i)
            assert S == D - (c*j-i*i) - ((C-c)*(J-j)-(I-i)**2)
            if D:
                assert (C*p2-I*p1,I*p2-J*p1,c*J-p3)==(D*c,D*i,C*j)
            else:
                assert (S,p1,p2,p3)==(0,0,0,0)
    print("Moment identities and signed recovery",trials)
    # Build the family greedily exactly as in the paper.
    for length in range(1,10):
        weights = [0]+[1]*((1<<length)-1)
        family = []
        for _ in range(8*length):
            test = 0
            for j in range(length):
                group = range(1<<j,2<<j)
                sums = [sum(weights[x] for x in group if (test & x).bit_count()%2==b)
                        for b in (0,1)]
                if sums[1]<sums[0]:
                    test |= 1<<j
            family.append(test)
            for x in range(1,1<<length):
                if not (x&test).bit_count()%2:
                    weights[x] *= 2
        assert max(weights)<1<<(6*length)
        for x in range(1,1<<length):
            assert sum((x&test).bit_count()%2 for test in family)>2*length
    print("Greedy test family, lengths 1..9 passed")


def pivot_checks():
    # The first three labels peel in three successive passes. Earlier
    # columns hit later pivots. One index per label is shared in all rows.
    columns = [
        (0,1,2, 4,5,6, 8,9),
        (3,1,2, 4,5,6, 8,10),
        (3,1,2, 7,5,6, 8,11),
    ]
    pivots = [0,4,8]
    assert all(p in columns[j] and all(p not in c for c in columns[j+1:])
               for j,p in enumerate(pivots))
    mod = 64
    bad = 0
    values = (-31,-3,0,2,31)
    for weight in product(values,repeat=3):
        f = [0]*12
        for j in reversed(range(3)):
            p = pivots[j]
            f[p] = (f[p]+weight[j]-sum(f[x] for x in columns[j])) % mod
        assert all(sum(f[x] for x in col)%mod == a%mod for col,a in zip(columns,weight))
        for sig in product(values,repeat=3):
            slots = [sum(a for a,col in zip(sig,columns) if v in col)%mod for v in range(12)]
            assert sum(f[v]*slots[v] for v in range(12))%mod==sum(a*b for a,b in zip(weight,sig))%mod
            bad+=int([slots[p] for p in pivots] != [x%mod for x in sig])
            for p,col,a in zip(pivots,columns,sig):
                read = slots[p]
                assert (read+32)%64-32==a
                for v in col:
                    slots[v]=(slots[v]-read)%mod
            assert not any(slots)
    assert bad>0
    # p1 expanded at two centers with distinct singleton tails. A row
    # selecting exactly one center is inactive although G[0,1] is 4.
    G = [[(v-u)*int(u==5) for v in (5,9)] for u in (5,9)]
    assert G[0][1]==4 and G[0][0]==G[1][1]==0 and sum(map(sum,G))==4
    print("Three-pass slots mod 64",len(values)**6,"wrong if only pivots cleared",bad)

def maps(values, side, axes, invert=False, transpose=False):
    """One-axis total replaces the output at zero. Apply to all axes."""
    values = values.copy()
    sign = -1 if invert else 1
    for a in range(axes):
        stride = side**a
        for start in range(0,len(values),stride*side):
            for p in range(start,start+stride):
                others = range(p+stride,p+side*stride,stride)
                if transpose:
                    for i in others:
                        values[i] += sign * values[p]
                else:
                    values[p] += sign * sum(values[i] for i in others)
    return values


def slice_checks():
    rng = Random(72)
    side, g = 11,4
    n = side**g
    digits = frozenset(range(g))
    C = [frozenset(t) for t in combinations(range(g),g//2)]
    R = [digits-c for c in C]
    pairs = [(j,h) for j in range(len(C)) for h in range(len(C)) if j!=h]
    requests = R+C+[C[j]-C[h] for j,h in pairs]
    # Repeated and overlapping slices must not overwrite one another.
    def reduced(i,positions):
        z = 0
        for p in positions:
            z = side*z+(i//side**(g-p-1))%side
        return z
    coord = {F:[reduced(i,sorted(digits-F)) for i in range(n)] for F in set(requests)}
    array = [rng.randint(-5,5) for _ in range(n)]
    coeff = maps(array,side,g)
    assert maps(coeff,side,g,True)==array
    adj = [0]*n
    wrong = [0]*n
    direct = [0]*n
    total = 0
    marginal = {}
    for F in requests:
        count = side**(g-len(F))
        total+=count
        embed = [i for i in range(n) if not reduced(i,sorted(F))]
        assert len(embed)==count
        result = maps([coeff[i] for i in embed],side,g-len(F),True)
        check = [0]*count
        y = [rng.randint(1,19) for _ in range(count)]
        for i,pos in enumerate(coord[F]):
            check[pos]+=array[i]
            direct[i]+=y[pos]
        assert result==check
        marginal[F] = result
        z = maps(y,side,g-len(F),True,True)
        for i,value in zip(embed,z):
            adj[i]+=value
            wrong[i]=value
    assert maps(adj,side,g,False,True)==direct
    errors=sum(a!=b for a,b in zip(maps(wrong,side,g,False,True),direct))
    assert errors>0
    print("Four 11-valued digits",len(requests),"slices",total,"ports",n,
          "transpose entries, overwrite errors",errors)
    # Direct sums over each layout vs. one shared product with corrections.
    s=side**(g//2)
    Y = [[rng.randint(-4,4) for _ in range(s)] for _ in C]
    mixed=[a*sum(Y[h][coord[r][i]] for h,r in enumerate(R)) for i,a in enumerate(array)]
    for j,c in enumerate(C):
        actual,desired = [0]*s,[0]*s
        for i,b in enumerate(mixed):
            z=coord[c][i]
            actual[z]+=b
            desired[z]+=array[i]*Y[j][coord[R[j]][i]]
        for h,ch in enumerate(C):
            if j==h:
                continue
            F = c-ch
            seen=set()
            for i,t in enumerate(coord[F]):
                if t not in seen:
                    seen.add(t)
                    actual[coord[c][i]]-=marginal[F][t]*Y[h][coord[R[h]][i]]
        assert desired==actual
    output = {1,2,3,4}
    vector = {3,4,5,6}
    assert set(range(1,9))-(output|vector)=={7,8}
    assert side**len(output|vector) * side**2 == side**8
    print("Layout-pair subtractions",len(pairs),"direct responses",s*len(C))
    for length,threshold,expected in [(2,2,-1),(2,1,1),(8193,2,8192)]:
        signed=sum((-1)**(length-i)*comb(length,i) for i in range(threshold))
        assert signed==expected
        if threshold==2:
            assert (-1)**length+(-1)**(length-1)==0!=signed
    print("Signed references at l=2 (toy / actual) and 8193 (actual)  -1 / 1 / 8192")


def constants():
    # Exact integer checks, including strict slack before rounding.
    assert 11**50<2**173
    assert 65536*50+212480*173<800717*50
    assert 2*3**11*20**6<512**5
    assert 3*8193<2**15 and 8193**8192 < 3*8192**8192
    assert Fraction(8193,8192)-1==Fraction(8192,8192**2)
    assert 1090**109*99**10<1089**109*100**10
    assert Fraction(109*23,250)-10==Fraction(7,250)>Fraction(99,8192**2)
    assert 125**500 < 2**345*23**92*102**408
    assert 11*151**2>500**2 and 651**500<500**500*2**191
    g,Qbits=424960,131072
    assert Fraction(31*g,100)-Qbits==Fraction(3328,5)>665
    assert Fraction(309*g,500)-2*Qbits==Fraction(12032,25)>481
    assert g+1<2**19 and 481-2*19==443
    assert 8191*65521 - 8192*(65512+1)==15
    assert g<7*65512
    for ell in range(1,8194):
        t=(ell+2047)//2048
        assert ell<=2048*t<=ell+2047 and t*2000<=ell+2047
    lam=Fraction(800717,65512)
    assert Fraction(49,2)-2*lam==Fraction(95,1724)>0
    assert Fraction(489,20)-2*lam==Fraction(11,2155)>0
    assert 4*(36*68+19)==9868
    k=638
    for N in (7*k,8*k):
        w=(N+1).bit_length()
        assert w==13 and 2*((49*w+1)//2)==k
    for w in range(32,513):
        p=(49*w+1)//2
        q=3*p**2+10*p+7
        T=(2**w-2-q)//(p+2)
        k=T+2*p+3
        total=(k+2*p)+(k+2*p+1)+p*(k+p-1)
        assert T>0 and total==q+(p+2)*T and (total+1).bit_length()==w
    print("Exponent threshold",4*lam,"slack at 49",Fraction(49,2)-2*lam)
    print("Formal k=638 instances, 481 successor-family sizes and 8193 padding indices passed")


if __name__=="__main__":
    page_checks()
    moment_checks()
    pivot_checks()
    slice_checks()
    constants()
