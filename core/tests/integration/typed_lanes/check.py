"""Run the word, Sobel and map checks together."""
import maps
import sobel
import words
from runner import run


if __name__ == "__main__":
    run(words.fixture, sobel.fixture, *maps.fixtures)
