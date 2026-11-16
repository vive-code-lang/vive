"""Locate checked outcome transfers by the Core call operands and exit labels."""
from dataclasses import dataclass


@dataclass(frozen=True)
class OutcomeTransfer:
    success: int
    refusal: int
    refusal_end: int
    snapshots: list[int]
    tag: int

    @classmethod
    def locate(cls, rows, call):
        operands, exits = rows[call].split(' -> ')
        outputs = operands.split()[-3:]
        good, bad = exits.split()
        success = rows.index(good + ':') + 1
        refusal = rows.index(bad + ':') + 1
        end = next(i for i in range(refusal, len(rows)) if rows[i].strip().startswith('jump '))
        moves = [(i, words[1], words[2]) for i in range(success, refusal - 1)
                 if (words := rows[i].split()) and words[0] == 'set']
        snapshots = [next(i for i, _, rhs in moves if rhs == output) for output in outputs]
        tag, = [i for i, _, rhs in moves if rhs == '1']
        return cls(success, refusal, end, snapshots, tag)
