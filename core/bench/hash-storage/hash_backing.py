"""Independent usable-capacity and allocation model for the two owned tables."""
from typing import NamedTuple


class Backing(NamedTuple):
    minimum: int
    insertion_growth: int
    allocations: int

    def reserve(self, entries):
        if entries == 0:
            return 0
        capacity = self.minimum
        while capacity < entries:
            capacity *= 2
        return capacity

    def initial_allocations(self, entries):
        return self.allocations if entries else 0

    def grow(self, capacity):
        return capacity * self.insertion_growth if capacity else self.minimum


# A map has one bucket store. A set has dense key slots and a separate directory.
BACKING = {"map": Backing(6, 2, 1), "set": Backing(4, 4, 2)}
