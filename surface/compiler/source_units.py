"""Lower complete Surface modules using their package declarations and typed procedure emitter."""
from pathlib import Path
import json
import sys

if __name__ == '__main__':
    sys.path.insert(0, str(Path(__file__).resolve().parents[2]))

from surface.compiler.model import Diagnostic
from surface.compiler.parser import Parser
from surface.compiler import package_bodies
from surface.compiler.package_contracts import ModuleContract


def lower(path, text):
    parser = Parser(text, allow_imports=True, source_name=path, experimental_byte_views=True)
    parser.record_syntax = True
    name, _, _ = parser.parse()
    module = ModuleContract(name, '', text, path, file_linkage=True)
    module.collect(text, path, definitions=True, parsed=parser)
    module.scope = {name: module}
    return package_bodies.lower(module, {path: text}, module.scope, set(), parsed={path: parser})[path]


if __name__ == '__main__':
    try:
        json.dump([[path, lower(path, text)] for path, text in json.load(sys.stdin)], sys.stdout)
    except (ValueError, Diagnostic) as error:
        sys.exit(str(error))
