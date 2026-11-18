"""Run Surface's unittest discovery in parallel, preserving module fixtures and load_tests."""
from concurrent.futures import ProcessPoolExecutor, as_completed
import io
import multiprocessing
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


def main(directory):
    start = time.monotonic()
    suites.extend(s for s in unittest.defaultTestLoader.discover(directory) if s.countTestCases())
    tests = skips = failures = 0
    with ProcessPoolExecutor(mp_context=multiprocessing.get_context('fork')) as workers:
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
    sys.exit(main(sys.argv[1]))
