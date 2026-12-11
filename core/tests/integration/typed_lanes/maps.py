"""Check all typed maps in Reference and native C."""
import map_arithmetic
import map_effects
import map_masks
import map_windows
from runner import run

fixtures = (map_arithmetic.fixture, map_effects.fixture, map_masks.fixture, map_windows.fixture)


if __name__ == "__main__":
    run(*fixtures)
