"""Walsh-mode certificates for the exact-TV radial family. Python standard library.

Run "python cube_check.py" beside cube_protocol.md. Reproduces cube_check.json
and cube_scan.jsonl.gz. The scan records an outward rational enclosure for every
upper bound tested up to and including the first certifying dimension.
"""
import gzip
import json
from fractions import Fraction as F
from pathlib import Path

Q8 = [F(12,16), F(13,16), F(14,16), F(15,16), F(19,20), F(39,40), F(79,80), F(159,160)]
COEFF = [F(-1,64), F(21,64), F(-21,16), F(1)]
TV = F(1,10**6)
SMIN = 16
TMAX = F(1,10**5)
AMIN = F(128,240975)
AMAX = AMIN + TMAX
L1 = sum(map(abs, COEFF))
NEGATIVE = -sum(x for x in COEFF if x < 0)
# 2 TV <= ||tH||_1+||moving||_1 <= L1*(t+AMAX/SMIN^4).
TMIN = 2*TV/L1 - AMAX/SMIN**4
assert 0 < TMIN < TMAX
UNIT = 2**256

def outward(x):
    return ((x*UNIT).__floor__(),(x*UNIT).__ceil__())

def mode(u, n, k):
    return ((1+u)/2)**(n-k) * ((1-u)/2)**k

def writejson(path, obj):
    path.write_text(json.dumps(obj, indent=2) + '\n')

def run(outdir):
    records = []
    certified = []
    for n in range(1,129):
        for k in range(1,n+1):
            qstar=max(F(0), 1-F(2*k,n))
            umax=mode(qstar,n,k)
            for q8 in Q8:
                us=[q8**(64//(4**j)) for j in range(4)]
                vals=[mode(u,n,k) for u in us]
                stationary=sum(a*v for a,v in zip(COEFF,vals))
                # Exact bound for every member of the family at fixed TV target.
                # Negative moving weights may only decrease the quadratic form.
                moving_upper = AMAX * NEGATIVE * umax / SMIN**4
                upper=vals[0] + (TMIN if stationary<0 else TMAX)*stationary + moving_upper
                assert vals[0]>0
                lo,hi=outward(upper)
                records.append([n,k,str(q8),lo,hi,int(upper<0)])
                if upper<0:
                    certified.append(dict(n=n, k=k, q8=str(q8), nodes=2**n,
                        gaussian_control=str(vals[0]),stationary_response=str(stationary),
                        moving_upper=str(moving_upper), upper=str(upper),
                        upper_decimal_approx=float(upper),
                        control_decimal_approx=float(vals[0])))
        if certified: break
    assert [(x['n'],x['k'],x['q8']) for x in certified]==[(35,2,'19/20')]
    assert F(certified[0]['upper']) < -F(403,10**13)
    summary=dict(geometric_parameters="cube {0,h}^n; q8=exp(-h^2/256); normalized quadratic uses weights Walsh signs /2^n",
        family="f=G_1+t sum_i b_i G_(2^i)-(2/P(16)+t) S^-4 sum_i b_i G_(S*2^i), P=(z-1)(z-1/4)(z-1/16)",
        hypothesis="TV(f,G_1)=1e-6; S>=16; 0<=t<=1e-5", coefficient_norm=str(L1),
        t_lower=str(TMIN), positive_moving_mass_constant=str(AMAX*NEGATIVE),
        maximum_S_power="S^-4 <= 16^-4", grid_q8=[str(x) for x in Q8],
        dimension_window=[1,128], last_tested_dimension=n, grid_step=1,
        walsh_degree="k=1,...,n", method="exact rational formula; no truncation or numerical integration",
        threshold="strictly negative upper bound", controls="Gaussian control positive for every tested mode; no failing 4D matrix below earlier bound",
        rows_tested=len(records), negative_upper_count=len(certified), first_and_deepest=certified,
        raw_columns=["dimension","Walsh degree","q8","floor(upper*2^256)","ceil(upper*2^256)","upper<0"])
    writejson(outdir/'cube_check.json',summary)
    raw=''.join(json.dumps(row,separators=(',',':'))+'\n' for row in records)
    (outdir/'cube_scan.jsonl.gz').write_bytes(gzip.compress(raw.encode(),mtime=0))
    return n,len(records),certified[0]['upper_decimal_approx']

if __name__=='__main__':
    print(run(Path(__file__).resolve().parent))
