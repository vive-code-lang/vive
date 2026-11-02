"""Load the tokenizer from an explicitly selected environment without executing site startup."""
import os
from pathlib import Path
import runpy
import sys
import sysconfig


def select_environment(environment):
    if environment:
        prefix = str(Path(environment).resolve())
        os.environ['VIVE_BENCH_TOKEN_ENV'] = prefix
        paths = sysconfig.get_paths(scheme='venv', vars={'base': prefix, 'platbase': prefix})
        for directory in (paths['purelib'], paths['platlib']):
            if directory not in sys.path:
                sys.path.insert(0, directory)


def python_command():
    return [sys.executable, "-I", "-S", "-B", str(Path(__file__).resolve())]


def load_tokenizer():
    try:
        import tiktoken
    except ModuleNotFoundError as error:
        if error.name == 'tiktoken':
            raise SystemExit('Token recounting requires tiktoken. Pass --tokenizer-env /path/to/venv '
                             'or set VIVE_BENCH_TOKEN_ENV to the environment containing it.') from error
        raise
    return tiktoken


if __name__ == '__main__':
    select_environment(os.environ.get('VIVE_BENCH_TOKEN_ENV'))
    script = Path(sys.argv[1]).resolve()
    sys.path.insert(0, str(script.parent))
    sys.argv = sys.argv[1:]
    runpy.run_path(str(script), run_name='__main__')
