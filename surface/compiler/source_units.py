"""Lower file-imported Surface declarations through the normal typed procedure emitter."""
from pathlib import Path
import json
import sys

if __name__ == '__main__':
    sys.path.insert(0, str(Path(__file__).resolve().parents[2]))

from surface.compiler.checking import Checked
from surface.compiler.model import Diagnostic
from surface.compiler.parser import Parser
from surface.compiler.profiles import DEFAULT_SOURCE_PROFILE
from surface.compiler.shared import ProcedureEmitter


class ImportedEmitter(ProcedureEmitter):
    def __init__(self, checked, names, formals):
        self.formals = set(formals)
        super().__init__(checked, names)

    def slot(self, kind='word'):
        slot = super().slot(kind)
        name = '_' + slot
        while name in self.formals:
            name = '_' + name
        self.slots[-1] = name
        self.slot_types[name] = self.slot_types.pop(slot)
        return name


def body(path, frame, text):
    """Check a structured implementation against its file's existing Core frame."""
    tokens = frame.split()
    start, stop = tokens.index('in') + 1, tokens.index('ok')
    name = tokens[tokens.index('proc') + 1]
    inputs, outputs = [], []
    for token in tokens[start:stop]:
        if token == 'val':
            continue
        field, _, kind = token.partition(':')
        if field.endswith('?') and kind == 'word':
            outputs.append(field[:-1])
        elif kind == 'word':
            inputs.append((field, field + ':Word'))
        elif kind in ('bytes', 'mutbytes', 'span'):
            mode = 'edit' if kind == 'mutbytes' else 'view'
            inputs.append((field, f'{mode} {field}:{"Words" if kind == "span" else "Bytes"}'))
        else:
            raise ValueError(f'{path}: {name}: a Surface body needs a representable Core parameter: {token}')
    if len(outputs) != 1:
        raise ValueError(f'{path}: {name}: expected a fresh word result')
    formals = [n for n, _ in inputs] + outputs
    signature = ', '.join(annotation for _, annotation in inputs)
    source = f'module body; domain Word=0..18446744073709551615; pub {name}({signature})->Word {{\n{text}\n}}'
    parser = Parser(source, source_name=path, experimental_byte_views=True)
    checked = Checked(source, parsed=parser, source_profile=DEFAULT_SOURCE_PROFILE)
    fn = checked.functions[name]
    emitter = ImportedEmitter(checked, {name: name}, formals)
    part, mapping = emitter.procedure(fn, entry=True, stage_results=True, checked_inputs=True, formal_names=formals)
    part[0] = frame
    locations = [1] * len(part)
    for entry in mapping:
        locations[entry['core_line'] - 1] = entry['line']
    return part, locations


def lower(path, text):
    source_lines = text.splitlines()
    if any(line.strip() == 'surface {' for line in source_lines):
        lines, locations = [], []
        i = 0
        while i < len(source_lines):
            if i + 1 < len(source_lines) and source_lines[i + 1].strip() == 'surface {':
                stop = i + 2
                while stop < len(source_lines) and source_lines[stop].strip() != 'end':
                    stop += 1
                if stop == len(source_lines) or source_lines[stop-1].strip() != '}':
                    raise ValueError(f'{path}:{i+2}: expected a complete Surface procedure body')
                try:
                    part, positions = body(path, source_lines[i], '\n'.join(source_lines[i+2:stop-1]))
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
    checked = Checked(text, parsed=parser, source_profile=DEFAULT_SOURCE_PROFILE)
    names = {name: name for name in checked.functions}
    lines, locations = [], []
    for name, fn in checked.functions.items():
        emitter = ProcedureEmitter(checked, names)
        part, mapping = emitter.procedure(fn, entry=fn.public, private=not fn.public,
                                          stage_results=fn.public)
        source = [fn.token.line] * len(part)
        for entry in mapping:
            source[entry['core_line'] - 1] = entry['line']
        lines.extend(part)
        locations.extend(source)
    return '\n'.join(lines), locations


if __name__ == '__main__':
    try:
        json.dump([[path, lower(path, text)] for path, text in json.load(sys.stdin)], sys.stdout)
    except (ValueError, Diagnostic) as error:
        sys.exit(str(error))
