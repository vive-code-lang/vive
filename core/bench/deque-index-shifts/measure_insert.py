"""Measure indexed insertion into reserved wrapped storage against stock Rust."""
from measure import HERE, KINDS, compare, model


if __name__ == "__main__":
    compare(HERE, KINDS, range(8, 14), model, "insert", 809147, __doc__)
