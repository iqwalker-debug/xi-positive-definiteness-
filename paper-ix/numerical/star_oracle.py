"""Evaluate a symmetric-star Gram certificate directly from five kernel samples.

Usage: python3 star_oracle.py INPUT.json
The JSON input is one object or a list of objects; see star_oracle_inputs.json.
Value strings are exact rationals (decimals and fractions are both accepted).
Each kernel sample is a closed [lower, upper] interval. The caller supplies
valid enclosures for one real radial kernel with K(0)=1 and positive h,s.
The arms are ±h e_i (i=1,...,d); the probe is s e_(d+1).
"""
import argparse
from fractions import Fraction
import json


def rational(value):
    if type(value) not in (int, str):
        raise ValueError("use an integer or a rational string for exact values")
    return Fraction(value)


def evaluate(request):
    d = request["d"]
    if type(d) is not int or d < 1:
        raise ValueError("d must be a positive integer")
    beta = rational(request["beta"])
    t = rational(request["t"])
    if t <= 0:
        raise ValueError("the unsigned probe coefficient t must be positive")
    signs = request.get("signs", [-1, 1])
    if not isinstance(signs, list) or not signs or any(
        type(sign) is not int or sign not in (-1, 1) for sign in signs
    ) or len(set(signs)) != len(signs):
        raise ValueError("signs must be a nonempty list of distinct values ±1")

    values = {}
    for name in ("K(h)", "K(sqrt(2)h)", "K(2h)", "K(s)", "K(sqrt(s^2+h^2))"):
        pair = request["values"][name]
        if not isinstance(pair, list) or len(pair) != 2:
            raise ValueError(f"{name} needs a closed [lower, upper] interval")
        lo, hi = map(rational, pair)
        if lo > hi:
            raise ValueError(f"reversed interval for {name}")
        values[name] = (lo, hi)

    # z gives 1/(2d) on every arm, -beta at the origin, ±t on the probe.
    # The normalized Gram quadratic form divides by ||z||_1^2.
    norm_squared = (1 + abs(beta) + t)**2
    records = []
    for sign in signs:
        diag = Fraction(1, 2*d)
        lo = hi = diag + beta**2 + t**2
        coefficients = (
            ("K(2h)", diag),
            ("K(sqrt(2)h)", 1 - 2*diag),
            ("K(h)", -2*beta),
            ("K(sqrt(s^2+h^2))", 2*sign*t),
            ("K(s)", -2*sign*t*beta),
        )
        for name, weight in coefficients:
            x, y = values[name]
            lower = weight * x
            upper = weight * y
            lo += min(lower, upper)
            hi += max(lower, upper)
        records.append({
            "sign": sign,
            "quadratic_interval": [str(lo), str(hi)],
            "l1_normalized_interval": [str(lo/norm_squared), str(hi/norm_squared)],
            "certified_negative_margin": str(max(Fraction(0), -hi/norm_squared)),
            "status": "certified negative" if hi < 0 else "unresolved",
        })
    return {
        "label": request.get("label", ""),
        "dimension": d + 1,
        "points": 2*d + 2,
        "coefficients_l1_norm_squared": str(norm_squared),
        "status": "certified negative" if any(
            item["status"] == "certified negative" for item in records
        ) else "unresolved",
        "signs": records,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", help="path to JSON input")
    path = parser.parse_args().input
    with open(path, encoding="utf-8") as handle:
        request = json.load(handle)
    if isinstance(request, list):
        output = [evaluate(item) for item in request]
    else:
        output = evaluate(request)
    print(json.dumps(output, indent=2, ensure_ascii=False))


if __name__ == "__main__":
    main()
