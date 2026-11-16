"""Lower file-imported Surface declarations through the normal typed procedure emitter."""
from pathlib import Path
from dataclasses import dataclass
import json
import sys

if __name__ == '__main__':
    sys.path.insert(0, str(Path(__file__).resolve().parents[2]))

from surface.compiler.checking import Checked
from surface.compiler.model import Diagnostic, MAX_NUMERIC
from surface.compiler.parser import Parser
from surface.compiler import package_bodies
from surface.compiler.package_contracts import Callable, ModuleContract, Parameter
from surface.compiler.pattern_bindings import nodes
from surface.compiler.profiles import DEFAULT_SOURCE_PROFILE


class ImportedEmitter(package_bodies.PackageEmitter):
    def __init__(self, checked, names, formals):
        self.formals = set(formals)
        super().__init__(checked, names, temporary_outputs=True, lazy_locals=True)

    def slot_name(self, index):
        name = '_' + super().slot_name(index)
        while name in self.formals:
            name = '_' + name
        return name


@dataclass
class WordFrame:
    name: str
    inputs: list
    outputs: list
    writable: set
    success: list
    failure: list
    ordinary_result: bool

    @classmethod
    def read(cls, path, header):
        tokens = header.partition('#')[0].split()
        name = tokens[tokens.index('proc')+1]
        stop = tokens.index('ok')
        args = tokens[tokens.index('in')+1:stop]
        inputs, outputs, writable = [], [], set()
        by_value=False
        for field in args:
            if field == 'val':
                by_value=True
                continue
            n, _, kind = field.partition(':')
            if n.endswith('?') and kind == 'word':
                outputs.append(n[:-1])
            elif kind == 'word':
                inputs.append(Parameter(n,'value','Word'))
                if not by_value:
                    writable.add(n)
            elif kind in ('bytes','mutbytes','span'):
                inputs.append(Parameter(n,'edit' if kind=='mutbytes' else 'view','Words' if kind=='span' else 'Bytes'))
            else:
                raise ValueError(f'{path}: {name}: unsupported Surface parameter {field}')
            by_value=False
        success=tokens[stop+1:tokens.index('err')]
        failure=tokens[tokens.index('err')+1:]
        ordinary=(len(outputs)==1 and args[-1] == outputs[0]+'?:word' and success==['=',*outputs] and failure==['='])
        return cls(name,inputs,outputs,writable,success,failure,ordinary)


def body(path, frame, text, result_place=None, peers=None):
    """Check the expressions and calls, then give Core the original frame."""
    signature=WordFrame.read(path,frame)
    name,outputs=signature.name,signature.outputs
    if result_place is not None:
        if outputs or result_place not in signature.writable or not ('=' in signature.success or result_place in signature.success):
            raise ValueError(f'{path}: {name}: the return destination must be a retained writable word')
    elif len(outputs) != 1 or outputs[0] not in signature.success or outputs[0] in signature.failure:
        raise ValueError(f'{path}: {name}: a value body initializes one fresh word on success')
    formals = [p.name for p in signature.inputs] + outputs
    params = ', '.join(('' if p.mode=='value' else p.mode+' ')+p.name+':'+p.type for p in signature.inputs)
    source = f'module body; domain Word=0..18446744073709551615; pub {name}({params})->Word {{\n{text}\n}}'
    parser = Parser(source, source_name=path, experimental_byte_views=True)
    parser.record_syntax = True
    module_name,_,functions=parser.parse()
    module=ModuleContract(module_name,'',source,path,types={'Word':['domain',[0,MAX_NUMERIC]]},file_linkage=True)
    # Only signatures actually named by this body enter its type environment.
    # A large source file pays once per call site, independent of its other definitions.
    for node in nodes(functions[name].body):
        if node.kind == 'call' and peers and node.value in peers and node.value not in module.functions:
            callee=WordFrame.read(path,peers[node.value])
            if not callee.ordinary_result:
                raise ValueError(f'{path}: {callee.name}: this call needs a shared interface for its result frame')
            module.functions[callee.name]=Callable(module,callee.name,tuple(callee.inputs),'Word',True,(),None,node.token.line)
    parsed=package_bodies.Declarations(module,path,source,{module_name:module},parser) if module.functions else parser
    checked = Checked(source, parsed=parsed, source_profile=DEFAULT_SOURCE_PROFILE)
    fn = checked.functions[name]
    emitter = ImportedEmitter(checked, {n:n for n in checked.functions}, formals)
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
        peers={}
        for line in source_lines:
            words=line.split()
            if words[:1] in (['private'],['policy']):
                words=words[1:]
            if len(words)>1 and words[0]=='proc':
                peers[words[1]]=line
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
                    part, positions = body(path, source_lines[i], '\n'.join(source_lines[i+2:stop-1]), destination, peers)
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
