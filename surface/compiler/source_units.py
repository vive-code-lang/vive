"""Lower file-imported Surface declarations through the normal typed procedure emitter."""
from pathlib import Path
import json
import sys

if __name__ == '__main__':
    sys.path.insert(0, str(Path(__file__).resolve().parents[2]))

from surface.compiler.checking import Checked
from surface.compiler.model import Diagnostic
from surface.compiler.parser import Parser
from surface.compiler import package_bodies
from surface.compiler.package_contracts import ModuleContract
from surface.compiler.profiles import DEFAULT_SOURCE_PROFILE
from surface.compiler.shared import ProcedureEmitter


class ImportedEmitter(ProcedureEmitter):
    def __init__(self, checked, names, formals):
        self.formals = set(formals)
        super().__init__(checked, names, temporary_outputs=True, lazy_locals=True)

    def slot(self, kind='word'):
        slot = super().slot(kind)
        name = '_' + slot
        while name in self.formals:
            name = '_' + name
        self.slots[-1] = name
        self.slot_types[name] = self.slot_types.pop(slot)
        return name


def body(path, frame, text, result_place=None):
    """Check a structured implementation against its file's existing Core frame."""
    tokens = frame.split()
    start, stop = tokens.index('in') + 1, tokens.index('ok')
    name = tokens[tokens.index('proc') + 1]
    inputs, outputs, writable = [], [], set()
    by_value = False
    for token in tokens[start:stop]:
        if token == 'val':
            by_value = True
            continue
        field, _, kind = token.partition(':')
        if field.endswith('?') and kind == 'word':
            outputs.append(field[:-1])
        elif kind == 'word':
            inputs.append((field, field + ':Word'))
            if not by_value:
                writable.add(field)
        elif kind in ('bytes', 'mutbytes', 'span'):
            mode = 'edit' if kind == 'mutbytes' else 'view'
            inputs.append((field, f'{mode} {field}:{"Words" if kind == "span" else "Bytes"}'))
        else:
            raise ValueError(f'{path}: {name}: a Surface body needs a representable Core parameter: {token}')
        by_value = False
    success = tokens[stop+1:tokens.index('err')]
    failure = tokens[tokens.index('err')+1:]
    if result_place is not None:
        if outputs or result_place not in writable or not ('=' in success or result_place in success):
            raise ValueError(f'{path}: {name}: the return destination must be a retained writable word')
    elif len(outputs) != 1 or outputs[0] not in success or outputs[0] in failure:
        raise ValueError(f'{path}: {name}: a value body initializes one fresh word on success')
    formals = [n for n, _ in inputs] + outputs
    signature = ', '.join(annotation for _, annotation in inputs)
    source = f'module body; domain Word=0..18446744073709551615; pub {name}({signature})->Word {{\n{text}\n}}'
    parser = Parser(source, source_name=path, experimental_byte_views=True)
    parser.record_syntax = True
    checked = Checked(source, parsed=parser, source_profile=DEFAULT_SOURCE_PROFILE)
    fn = checked.functions[name]
    emitter = ImportedEmitter(checked, {name: name}, formals)
    part, mapping = emitter.procedure(fn, entry=True, stage_results=True, checked_inputs=True,
                                      formal_names=formals, result_place=result_place)
    part[0] = frame
    locations = [1] * len(part)
    for entry in mapping:
        locations[entry['core_line'] - 1] = entry['line']
    return part, locations


def lower(path, text):
    source_lines = text.splitlines()
    if any(line.lstrip().startswith('surface ') for line in source_lines):
        lines, locations = [], []
        i = 0
        while i < len(source_lines):
            marker = source_lines[i+1].split() if i+1 < len(source_lines) else []
            if marker[:1] == ['surface']:
                if marker != ['surface','{'] and not (len(marker)==4 and marker[1]=='->' and marker[3]=='{'):
                    raise ValueError(f'{path}:{i+2}: expected surface {{ or surface -> place {{')
                destination = marker[2] if len(marker)==4 else None
                stop = i + 2
                while stop < len(source_lines) and source_lines[stop].strip() != 'end':
                    stop += 1
                if stop == len(source_lines) or source_lines[stop-1].strip() != '}':
                    raise ValueError(f'{path}:{i+2}: expected a complete Surface procedure body')
                try:
                    part, positions = body(path, source_lines[i], '\n'.join(source_lines[i+2:stop-1]), destination)
                except Diagnostic as error:
                    raise ValueError(f'{path}:{i+error.token.line+1}: {error.code}: {error.message}') from error
                lines.extend(part)
                locations.extend(i + 1 + n for n in positions)
                i = stop + 1
            else:
                lines.append(source_lines[i])
                locations.append(i + 1)
                i += 1
        return '\n'.join(lines), locations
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
