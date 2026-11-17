"""Additive explicit-Byte recipe; frozen original source/provider/oracles stay intact."""
import importlib.util
from pathlib import Path

CORRECTION = 'explicit-byte-operands-1'
ORIGINAL_PACKET = 'dd6ebcbe0c59197894d55fe7192ca1567a95b988'


def base():
    path=Path(__file__).with_name('sources.py')
    spec=importlib.util.spec_from_file_location('_phase_original_frozen_source',path)
    result=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(result)
    return result


def correct(text):
    # Convert operands BEFORE arithmetic. Byte(17+i) first used Count(i)'s
    # intermediate bound2; an outer conversion does not widen that arithmetic.
    if text.count('Byte(17+i)')!=1 or text.count('Byte(33+i)') not in (1,2):
        raise ValueError('exact frozen Byte arithmetic anchors required')
    return text.replace('Byte(17+i)','Byte(17)+Byte(i)').replace('Byte(33+i)','Byte(33)+Byte(i)')


def source(treatment):
    return correct(base().source(treatment))


def negative_source(kind):
    return correct(base().negative_source(kind))


def native_provider():
    return base().native_provider()


def materialize(directory,treatment):
    directory=Path(directory);directory.mkdir(parents=True,exist_ok=True)
    (directory/'provider.vive').write_text(native_provider())
    (directory/'case.vive').write_text(source(treatment))
    return directory/'case.vive'
