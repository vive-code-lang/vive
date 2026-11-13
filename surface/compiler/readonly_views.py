"""Source identity and exact Core carriers for synchronous incoming views."""
from .model import HostCaptureType, HostType, MutableBytesType, Type, fail
from .profiles import SourceProfile


def is_byte_type(checked, kind):
    if kind != 'Bytes':
        return False
    if checked.source_profile is SourceProfile.READONLY_BYTES:
        return not any(kind in table for table in (checked.domains, checked.sums, checked.resources, getattr(checked, 'records', {})))
    return checked.library is not None and checked.library.experimental_byte_views


def is_mutable_byte_type(checked, kind):
    return (isinstance(kind, MutableBytesType) and
            checked.source_profile is SourceProfile.READONLY_BYTES and is_byte_type(checked, 'Bytes'))


def is_byte_view_type(checked, kind):
    return is_byte_type(checked, kind) or is_mutable_byte_type(checked, kind)


def is_word_span_type(checked, kind):
    return (kind == 'Words' and checked.source_profile is SourceProfile.READONLY_BYTES and
            not any(kind in table for table in (checked.domains, checked.sums, checked.resources, getattr(checked, 'records', {}))))


def readonly_core_kind(checked, kind):
    # Historical carrier helper: physical borrowing does not imply read access.
    if is_mutable_byte_type(checked, kind):
        return 'mutbytes'
    if isinstance(kind, HostCaptureType):
        return kind.core
    if isinstance(kind, HostType):
        return kind.name
    if is_byte_type(checked, kind):
        return 'bytes'
    if is_word_span_type(checked, kind):
        return 'span'
    return None


def is_readonly_type(checked, kind):
    return readonly_core_kind(checked, kind) is not None


def prepare_word_spans(checked, parser):
    kinds = {readonly_core_kind(checked, annotation)
             for fn in checked.functions.values() for annotation in fn.annotations.values()}
    checked.has_word_spans = 'span' in kinds
    if not checked.has_word_spans:
        return
    token = next(param for fn in checked.functions.values() for param, _ in fn.params
                 if is_word_span_type(checked, fn.annotations.get(param.text)))
    if 'bytes' in kinds:
        fail('S_VIEW', 'the first Words profile excludes builtin Bytes/Words mixtures across the Source graph', token)
    if checked.resources:
        fail('S_VIEW', 'the first Words profile excludes resource mixtures', token)
    for fn in checked.functions.values():
        roots = [token for token, _ in fn.params if is_word_span_type(checked, fn.annotations.get(token.text))]
        if len(roots) > 1:
            fail('S_VIEW', 'the first Words profile admits at most one incoming root per function', fn.token)


def word_span_argument(checked, node, scopes):
    if node.kind != 'name':
        fail('S_VIEW', 'Words arguments must name their whole incoming root', node.token)
    binding = checked.lookup(scopes, node)
    if not is_word_span_type(checked, binding.type.root().name):
        fail('S_VIEW', 'Words requires its exact incoming read-only word-span root', node.token)
    node.binding, node.type = binding, Type('Words')
