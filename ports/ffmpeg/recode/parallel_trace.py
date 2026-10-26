"""Validate frame and packet custody using each worker's local history and the shared FIFO."""
from collections import Counter
from dataclasses import dataclass
import errno


@dataclass(frozen=True)
class Picture:
    shell: int
    source_pts: int
    planes_and_buffers: tuple


def pointer(value):
    return 0 if value in ("(nil)", "NULL") else int(value, 16)


def check_workers(roles, successful):
    for role, events in roles.items():
        steps = ["start", "finish", "join"] if role == "decode" else ["start", "finish"]
        assert list(events) == steps, (role, events)
        assert len({tid for tid, _ in events.values()}) == 1, (role, events)
        if successful:
            assert all(ok for _, ok in events.values()), (role, events)
    decode, encode = roles["decode"], roles["encode"]
    assert decode["finish"] == decode["join"], decode
    assert decode["start"][0] != encode["start"][0], "both stages ran on one thread"
    return {role: events["finish"][1] for role, events in roles.items()}


def inspect(log, *, successful, hflip=False):
    decoded, accepted, attempts, decoder_clocks, encoder_clocks = {}, [], [], [], []
    flipped = {}
    receives, writes, decoder_drain, totals = [], [], [], {}
    active, acquisitions, occupied = set(), Counter(), {}
    roles = {name: {} for name in ("decode", "encode")}
    offered, taken, dropped, refused, full = [], [], [], [], []
    cell = pending_packet = None
    flushing_decoder = False
    ended = cancel = header = trailers = decoder_attempts = decoder_again = 0
    for raw in log.splitlines():
        if "VIVE_" not in raw:
            continue
        assert raw.startswith("VIVE_") and raw.count("VIVE_") == 1, f"interleaved trace: {raw}"
        row = raw.split()
        if row[0] == "VIVE_RECODE_FRAME":
            _, op, shell, source_pts, pts, num, den, rc, *planes = row
            picture = Picture(pointer(shell), int(source_pts), tuple(map(pointer, planes)))
            assert len(planes) == 6 and picture.shell and all(picture.planes_and_buffers), raw
            clock = [int(pts), f"{num}/{den}"]
            if op == "decode":
                assert picture.source_pts not in decoded and picture.shell not in occupied, raw
                decoded[picture.source_pts] = occupied[picture.shell] = picture
                decoder_clocks.append(clock)
                if flushing_decoder:
                    decoder_drain.append(picture.source_pts)
            elif op == "hflip":
                original = decoded[picture.source_pts]
                assert hflip and picture.source_pts not in flipped and occupied[picture.shell] == original, raw
                assert taken[-1] == (len(accepted), picture.shell, picture.source_pts), raw
                for field in (0, 1):  # plane addresses and AVBuffer identities
                    assert set(original.planes_and_buffers[field::2]).isdisjoint(picture.planes_and_buffers[field::2]), raw
                flipped[picture.source_pts] = occupied[picture.shell] = picture
            else:
                expected = flipped if hflip else decoded
                assert op == "send" and expected.get(picture.source_pts) == occupied.get(picture.shell) == picture, raw
                index = int(pts)
                assert index == len(accepted) and index < len(taken), raw
                assert taken[index] == (index, picture.shell, picture.source_pts), raw
                attempts.append(int(rc))
                if int(rc) == 0:
                    accepted.append(picture.source_pts)
                    encoder_clocks.append(clock)
                elif successful:
                    assert int(rc) == -2, raw  # normalized encoder EAGAIN
        elif row[0] == "VIVE_RECODE_PACKET":
            _, op, *identity, rc = row
            assert len(identity) == 6 and all(pointer(x) for x in identity[:3]), raw
            if op == "read":
                assert pending_packet is None, raw
                pending_packet = identity
            else:
                assert op == "send" and identity == pending_packet, raw
                decoder_attempts += 1
                if int(rc) == -errno.EAGAIN:
                    decoder_again += 1
                elif successful:
                    assert int(rc) == 0, raw
        elif row[0] == "VIVE_ENCODE_TS":
            _, op, *fields = row
            assert op in ("receive", "write") and len(fields) == 5, raw
            (receives if op == "receive" else writes).append(list(map(int, fields)))
        elif row[0] in ("VIVE_ENCODE", "VIVE_TRANSCODE"):
            prefix, op, kind, handle, value = row
            ident = (kind, pointer(handle))
            if op == "acquire":
                assert ident not in active, raw
                active.add(ident)
                acquisitions[kind] += 1
            elif op == "release":
                assert ident in active and (kind != "frame" or ident[1] not in occupied), raw
                active.remove(ident)
            elif op == "dirty":
                raise AssertionError(raw)
            elif (op, kind) in (("empty", "unref"), ("unref", "frame")):
                del occupied[ident[1]]
            elif (prefix, op, kind) == ("VIVE_TRANSCODE", "unref", "packet"):
                pending_packet = None
            elif (prefix, op, kind) == ("VIVE_TRANSCODE", "flush", "ok"):
                flushing_decoder = True
            elif op == "phase":
                header += kind == "header"
                trailers += kind == "trailer"
            elif op == "done":
                assert kind not in totals, raw
                totals[kind] = int(value)
        elif row[:2] == ["VIVE_PARALLEL", "worker"]:
            _, _, op, role, tid, ok = row
            assert op not in roles[role], raw
            roles[role][op] = (tid, int(ok))
        elif row[:2] == ["VIVE_PARALLEL", "queue"]:
            _, _, op, index, shell, source_pts = row
            item = (int(index), pointer(shell), int(source_pts))
            if op in ("put", "get", "drop", "refused", "full"):
                picture = decoded.get(item[2])
                assert picture and picture.shell == item[1] and occupied.get(picture.shell) == picture, raw
            if op == "put":
                assert not cancel and cell is None and item[0] == len(offered), raw
                offered.append(item)
                cell = item
            elif op in ("get", "drop"):
                assert item == cell and (op == "drop" or not cancel), raw
                (taken if op == "get" else dropped).append(item)
                cell = None
            elif op == "full":
                assert cell is not None and item[0] == len(offered), raw
                full.append(item)
            elif op == "refused":
                refused.append(item)
            elif op == "cancel":
                cancel += 1
            elif op == "end":
                ended += 1
            else:
                raise AssertionError(raw)

    assert not active and not occupied and cell is None and not pending_packet, (active, occupied, cell, pending_packet)
    assert header == trailers <= 1 and ended == 1 and cancel <= 1, (header, trailers, ended, cancel)
    workers = check_workers(roles, successful)
    if successful:
        assert not cancel and not dropped and not refused and offered == taken, (offered, taken)
        assert len(accepted) == len(taken) == len(decoded), (accepted, taken, decoded)
        if hflip:
            assert len(flipped) == len(accepted)
        assert totals == {"frames": len(accepted), "packets": len(writes)}, totals
    else:
        assert not totals, f"failed job published counters {totals}"

    return dict(decoded=decoded, flipped=flipped, accepted=accepted, attempts=attempts, decoder_clocks=decoder_clocks,
                encoder_clocks=encoder_clocks, decoder_drain=decoder_drain, receives=receives, writes=writes,
                acquired=dict(acquisitions), worker_status=workers, offered=offered, taken=taken, dropped=dropped,
                refused=refused, full=full, cancel=cancel, header=header, trailers=trailers,
                decoder_attempts=decoder_attempts, decoder_again=decoder_again)
