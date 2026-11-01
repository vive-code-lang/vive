"""Public Surface compiler entry points."""
from .model import (Binding, CoreTarget, Diagnostic, Forwarding, Function, MAX_DOMAIN,
                    Node, OutcomeType, PROFILE, ResultType, SumType, Token, Type, fail, unify)
from .parser import PRECEDENCE, RESERVED, Parser, lex
from .checking import Checked, is_byte_type
from .lowering import EXPORT_ENTRY, MAX_WORD, Emitter, export_target


def compile_source(source, entry, args):
    checked = Checked(source)
    core, mapping = Emitter(checked).program(entry, args)
    return core, mapping, checked.api()
