"""Replay the mixed implementation clients listed in README.md."""
from check import replay


if __name__ == "__main__":
    replay(__file__)
    print('Standalone and package clients passed Reference, native and compiled import checks.')
