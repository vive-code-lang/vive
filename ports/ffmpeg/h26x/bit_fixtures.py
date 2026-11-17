"""Write signed and unsigned Exp-Golomb codes for H.26x syntax fixtures."""


def ue(value):
    bits = format(value + 1, "b")
    return "0" * (len(bits) - 1) + bits


def se(value):
    return ue(-2 * value if value <= 0 else 2 * value - 1)
