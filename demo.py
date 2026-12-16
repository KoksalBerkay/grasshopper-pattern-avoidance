"""Reproduce the diagram and test the decoding rule on sampled readings."""
from itertools import groupby
from random import Random


def expand(j, tokens):
    sizes = [j, j * (j + 1)]
    text, owners = [], []
    for i, token in enumerate(tokens):
        for color, long in enumerate(token):
            n = sizes[long]
            text.extend(str(color) * n)
            owners.extend([i] * n)
    return "".join(text), owners


def decode_readout(j, readout):
    runs = [len(list(r)) for _, r in groupby(readout)]
    if not runs:
        return []
    if readout[0] == "1":
        runs.insert(0, 0)
    if readout[-1] == "0":
        runs.append(0)
    pairs = list(zip(runs[::2], runs[1::2]))
    return [(int(a > j), int(b > j)) for a, b in pairs[1:-1]]


def check_trace(j, tokens, path):
    text, owner = expand(j, tokens)
    assert all(1 <= b - a <= j for a, b in zip(path, path[1:]))
    seen = "".join(text[i] for i in path)
    lo, hi = owner[path[0]], owner[path[-1]]
    recovered = decode_readout(j, seen)
    assert recovered == tokens[lo + 1:hi]
    assert len(seen) <= 2 * j * (j + 1) * (len(recovered) + 2)
    return seen, recovered


def main():
    tokens = [(0, 1), (1, 0), (0, 1)]
    path = list(range(3, 20, 2))
    print("Binary decoder example")
    print("  tokens:  ", tokens)
    print("  text:    ", expand(2, tokens)[0])
    print("  indices: ", path)
    print("  decoder: ", check_trace(2, tokens, path))

    rng = Random(23)
    for _ in range(10_000):
        j = rng.randrange(1, 10)
        tokens = [(rng.randrange(2), rng.randrange(2)) for _ in range(rng.randrange(1, 9))]
        text, _ = expand(j, tokens)
        path = [rng.randrange(len(text))]
        while rng.randrange(12):
            q = path[-1] + rng.randrange(1, j + 1)
            if q >= len(text):
                break
            path.append(q)
        check_trace(j, tokens, path)
    print("10,000 seeded decoder checks passed (illustrative, not a proof).")


if __name__ == "__main__":
    main()
