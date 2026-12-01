"""Reconstruct exact controls and compare with explicit 56-point Gram forms."""
from fractions import Fraction as Q
import json
from pathlib import Path

from star_oracle import evaluate

EXAMPLES = Path(__file__).with_name("star_oracle_inputs.json")
RESULTS = Path(__file__).with_name("star_oracle_results.json")


def example(label, mixture, radius):
    # s=h, h²=16 log(2), Gaussian transforms have one-step values 1/16, 1/2.
    def sample(k):
        v = sum(weight*base**k for weight,base in mixture)
        return [str(v-radius), str(v+radius)]
    return dict(label=label, d=27, beta="1/16", t="7/320",
                geometry="s=h, h^2=16 log(2)",
                values={"K(h)": sample(1), "K(sqrt(2)h)": sample(2),
                        "K(2h)": sample(4), "K(s)": sample(1),
                        "K(sqrt(s^2+h^2))": sample(2)})


def direct(mixture, sign):
    # Integer coordinates in units of h. These form a 28-dimensional set.
    coords = [tuple([0]*28)]
    coeffs = [-Q(1,16)]
    for axis in range(27):
        for side in (-1,1):
            x = [0]*28
            x[axis] = side
            coords.append(tuple(x))
            coeffs.append(Q(1,54))
    coords.append(tuple([0]*27+[1]))
    coeffs.append(sign*Q(7,320))
    kernels = {k:sum(w*b**k for w,b in mixture) for k in (0,1,2,4)}
    total = Q(0)
    for x,cx in zip(coords,coeffs):
        for y,cy in zip(coords,coeffs):
            k = sum((u-v)**2 for u,v in zip(x,y))
            total += cx*cy*kernels[k]
    return total


def main():
    signed = [(Q(11,10), Q(1,16)), (-Q(1,10), Q(1,2))]
    gaussian = [(Q(1), Q(1,16))]
    specs = [("signed Gaussian example, exact",signed,Q(0)),
             ("Gaussian control, exact",gaussian,Q(0)),
             ("signed Gaussian example, ±1/2^20",signed,Q(1,2**20)),
             ("signed Gaussian example, ±1/64",signed,Q(1,64))]
    requests = [example(*spec) for spec in specs]
    assert requests == json.loads(EXAMPLES.read_text())
    form_values = {label:[direct(mix,s) for s in (-1,1)] for label,mix,radius in specs}
    output = [evaluate(request) for request in requests]
    assert output == json.loads(RESULTS.read_text())
    for ((label,mix,radius), record) in zip(specs,output):
        for truth,item in zip(form_values[label],record["signs"]):
            lo,hi = map(Q,item["quadratic_interval"])
            assert lo <= truth <= hi
            if radius == 0:
                assert lo == truth == hi
    assert [r["status"] for r in output] == [
        "certified negative","unresolved","certified negative","unresolved"]
    print("PASS 4 oracle controls; 8 direct 56-point Gram forms enclosed")


if __name__ == "__main__":
    main()
