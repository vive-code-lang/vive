"""Recursive specification for three-node histories with at most one parent per node."""
from itertools import product


def observe(parents, availability, root, depth, fuel):
    ancestors = set()
    order = []

    def visit(node):
        nonlocal fuel
        if fuel == 0:
            return 5, node
        fuel -= 1
        if len(ancestors) == depth:
            return 4, node
        if availability[node] != 1:
            return (1 if availability[node] == 0 else 2), node

        ancestors.add(node)
        parent = parents[node]
        if parent != 3:
            if fuel == 0:
                return 5, parent
            fuel -= 1
            if parent in ancestors:
                return 3, parent
            fault = visit(parent)
            if fault is not None:
                return fault
        ancestors.remove(node)
        order.append(node)
        return None

    refused = visit(root)
    if refused is not None:
        reason, problem = refused
        return reason, problem, []
    return 0, root, order


def encode(digits, base):
    return sum(value * base**position for position, value in enumerate(digits))


def result_words(fault, order):
    if fault:
        return 1, fault
    # Output starts at the most significant node. Digits 1..3 preserve its length.
    encoded = 0
    for node in order:
        encoded = encoded * 4 + node + 1
    return 0, encoded


def inputs():
    for parents in product(range(4), repeat=3):
        for availability in product(range(3), repeat=3):
            yield parents, availability
