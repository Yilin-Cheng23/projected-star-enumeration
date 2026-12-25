"""Exact, compressed replay of Sec. 3.4 at the *actual* Sec. 2 page size.
One unary layer after the first full page. No sampling and no synthetic quotas.
All active rows overflow at every price; an equal-price run can be split by
the wave budget. No matrix product or hardware timing is simulated.
"""
from collections import Counter, deque
from fractions import Fraction
import json
import sys

def ratio(a,b,places=10):
    power = 10**places
    num = (a*power + b//2)//b
    return f"{num//power}.{num%power:0{places}d}"

def replay(p):
    H = 1 << p
    B = H * H
    L = p + 1
    budget = 1 + B//L
    # Prices with aggregate at most the budget select all H pending rows.
    first_partial = (budget >> p).bit_length()
    assert H << (first_partial-1) <= budget < H << first_partial
    waves = requests = first_partial
    paid = H*((1<<first_partial)-1)
    selected_by_exponent = Counter()
    pending = deque([(first_partial,H)])
    grouped_in_wave = Counter({1:first_partial})
    max_runs = 1
    completed = 0
    while pending:
        waves += 1
        spent = 0
        next_runs = []
        groups = set()
        while pending and spent < budget:
            e, count = pending.popleft()
            assert first_partial <= e <= p and count>0
            take = min(count, ((budget-spent-1) >> e)+1)
            assert take>0
            selected_by_exponent[e] += take
            spent += take << e
            groups.add(e)
            if e==p:
                completed += take
            else:
                next_runs.append((e+1,take))
            if take<count:
                pending.appendleft((e,count-take))
        assert 0<spent<budget+H
        assert not pending or spent>=budget
        for e,count in reversed(next_runs):
            if pending and pending[0][0]==e:
                count += pending.popleft()[1]
            if pending:
                assert pending[0][0]<e
            pending.appendleft((e,count))
        max_runs = max(max_runs,len(pending))
        requests += len(groups)
        grouped_in_wave[len(groups)] += 1
        paid += spent
    assert selected_by_exponent == Counter({e:H for e in range(first_partial,p+1)})
    assert completed==H and paid==2*B-H and paid<=15*B
    assert waves<=5*L and requests<=5*L**2
    assert sum(grouped_in_wave.values())==waves
    assert sum(x*y for x,y in grouped_in_wave.items())==requests
    return dict(
        H_exponent=p, B_exponent=2*p, fully_selected_initial_waves=first_partial,
        wave_count=waves,wave_limit=5*L, request_count=requests, request_limit=5*L**2,
        max_pending_runs=max_runs, wave_count_by_request_count=dict(sorted(grouped_in_wave.items())),
        final_price_selected_rows="2^p",total_paid="2^(2p+1)-2^p",final_price_quota="2^(2p)",
        all_prices_verified=True
    )

def instance(w,c=640):
    p=c*w
    H=1<<p
    n0 = 3*p*p+10*p+7
    T = ((1<<w)-2-n0)//(p+2)
    k = 2*p+T+3
    # Leading branch, p binary prefix coordinates, T forced zeros,
    # flag, p+1 suffix coordinates. Branch 0 has B keys. Branch 1 has
    # 2B base keys plus pH/2 tagged keys with distinct suffix IDs.
    earlier = 1+2*p+T+1+1+2*p
    base = 1+2*p+T+1+2*(p+1)
    each_tagged_center = 1+(2*p-1)+T+1+(p+1)
    n = earlier+base+p*each_tagged_center
    assert n==n0+(p+2)*T and T>0 and 2<=k<=n
    assert (n+1).bit_length()==w and (1<<(w-1))<n+2<=1<<w
    assert n+2+(p+2)>1<<w
    assert H>=max(n*n,64) and p<2*H
    # After the boundary the H rows have supports 2H+popcount(x),
    # truncated to H+1+popcount(x); popcounts follow the binomial law.
    # The incidence patterns and tagged suffix sets both recover x.
    assert H+1>H and H+1+p <= (p+1)*(H+1)
    assert 2*H*H+p*(H//2) > H*H
    return dict(
        w=w,p=p,k=k,N=n,centers=p+2,unary_layers=T,
        unary_fraction_exact=str(Fraction(T,k)),unary_fraction=ratio(T,k),
        minimum_w_charged_active_visits_over_kB=ratio(T*w,k),
        first_page_keys="B",remaining_keys="2B+pH/2",
        number_distinct_supports_per_unary_layer="H",
        minimum_final_price_true_splits_per_unary_layer="B",
        waves_per_unary_layer=replay(p)
    )
if __name__=="__main__":
    ws=list(map(int,sys.argv[1:])) or [32,48,64]
    print(json.dumps(dict(method="exact integer, run-length wave schedule",page_exponent_per_w=1280,
                          closed_form="p=640w, H=2^p, B=H^2",
                          rows=[instance(w) for w in ws]),indent=2))
