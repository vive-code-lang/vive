"""Run Surface unittest groups or named tests, preserving module fixtures and load_tests."""
import argparse
from concurrent.futures import ProcessPoolExecutor, as_completed
import io
import multiprocessing
import os
from pathlib import Path
import sys
import time
import unittest


# load_tests can construct local classes that cannot be pickled. Workers
# inherit the discovered suites, and the executor sends only their indices.
suites = []


def run_module(index):
    log = io.StringIO()
    result = unittest.TextTestRunner(stream=log, verbosity=0, warnings='default').run(suites[index])
    return result.testsRun, len(result.skipped), None if result.wasSuccessful() else log.getvalue()


def collect(directory, names, match):
    loader = unittest.TestLoader()
    if match:
        loader.testNamePatterns = [match if '*' in match else f'*{match}*']
    sys.path[:0] = [str(directory.resolve()), str(Path(__file__).resolve().parents[1])]
    named = []
    for name in names or ['']:
        path = directory / name
        if path.is_dir():
            yield from loader.discover(str(path), top_level_dir=str(directory))
        else:
            named.append(name)
    if named:
        yield loader.loadTestsFromNames(named)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('directory', type=Path)
    parser.add_argument('names', nargs='*')
    parser.add_argument('--match')
    args = parser.parse_args()
    start = time.monotonic()
    suites.extend(s for s in collect(args.directory, args.names, args.match) if s.countTestCases())
    if len(suites) <= 1:
        result = unittest.TextTestRunner(warnings='default').run(unittest.TestSuite(suites))
        return 0 if result.wasSuccessful() and result.testsRun else 1
    tests = skips = failures = 0
    jobs = min(len(suites), os.cpu_count() or 1)
    with ProcessPoolExecutor(max_workers=jobs, mp_context=multiprocessing.get_context('fork')) as workers:
        for future in as_completed([workers.submit(run_module, i) for i in range(len(suites))]):
            count, skipped, failure = future.result()
            tests += count
            skips += skipped
            if failure is not None:
                failures += 1
                print(failure, file=sys.stderr)
    print(f'Ran {tests} tests in {time.monotonic() - start:.3f}s', file=sys.stderr)
    if failures or not tests:
        return 1
    print(f'OK (skipped={skips})', file=sys.stderr)
    return 0


if __name__ == '__main__':
    sys.exit(main())
