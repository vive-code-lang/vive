"""Vive's compiler drivers and host build tools."""


def input_parser(prog):
    """Parse options alongside verbatim Vive host inputs such as -1.2e+3."""
    import argparse
    import re

    parser = argparse.ArgumentParser(prog=prog)
    # argparse otherwise reads negative numbers with an exponent as options.
    parser._negative_number_matcher = re.compile(r"^-\.?\d")
    return parser
