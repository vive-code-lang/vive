"""Expose the owning window-alias packet to normal component discovery."""
import importlib.util
from pathlib import Path


path = Path(__file__).resolve().parents[1] / 'libraries/word-spans/window-forwarding/test_source.py'
spec = importlib.util.spec_from_file_location('word_window_alias_source', path)
module = importlib.util.module_from_spec(spec)
spec.loader.exec_module(module)
WordWindowAliases = module.WordWindowAliases
