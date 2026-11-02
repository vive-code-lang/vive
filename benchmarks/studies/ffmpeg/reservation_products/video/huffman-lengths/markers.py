"""Place the original nested R57 frame timers in the matched native encoder."""
import re

FUNCTIONS = {
    "huffman": {"ff_huff_gen_len_table": "LENGTH_MODEL"},
    "huffyuv": {"ff_huffyuv_generate_bits_table": "CANONICAL"},
    "huffyuvenc": {
        "encode_frame": "FRAME_E", "store_table": "RUN_WRITE", "store_huffman_tables": "TABLE_OTHER",
        "huffyuv_save_stats": "ADAPT_STATE", "huffyuv_frame_tables": "ADAPT_STATE",
        "huffyuv_publish_packet": "PACKET_FINISH", "encode_422_bitstream": "ENTROPY_422",
        "encode_gray_bitstream": "ENTROPY_GRAY", "encode_plane_bitstream": "ENTROPY_PLANES",
        "encode_bgra_bitstream": "ENTROPY_BGR",
    },
}
PREDICTIONS = {
    "sub_left_prediction": "PRED_LEFT", "sub_left_prediction_rgb24": "PRED_LEFT",
    "sub_left_prediction_bgr32": "PRED_LEFT", "s->llvidencdsp.sub_median_pred": "PRED_MEDIAN",
    "sub_median_prediction": "PRED_MEDIAN", "s->llvidencdsp.diff_bytes": "PRED_PLANE",
    "diff_bytes": "PRED_PLANE",
}


def body(text, name):
    match = re.search(r"^(?:static )?(?:av_\w+ )?(?:inline )?(?:void|int|bool)\s+" +
                      name + r"\s*\(", text, re.MULTILINE)
    start = text.index("{", match.end())
    return start, text.index("\n}\n", start)


def calls(text, sites):
    pattern = re.compile(r"(?<![A-Za-z_0-9.>])(" +
                         "|".join(sorted(map(re.escape, sites), key=len, reverse=True)) + r")\s*\(")
    edits = []
    for match in pattern.finditer(text):
        depth, end = 1, match.end()
        while depth:
            depth += (text[end] == "(") - (text[end] == ")")
            end += 1
        edits.append((match.start(), end, sites[match.group(1)]))
    for start, end, kind in reversed(edits):
        text = text[:start] + "HF_CALL(" + kind + ", " + text[start:end] + ")" + text[end:]
    return text


def instrument(unit, text, mode):
    if unit == "huffyuvenc":
        start, end = body(text, "huffyuv_encode_pixels")
        text = text[:start] + calls(text[start:end], PREDICTIONS) + text[end:]
        text = calls(text, {"s->bdsp.bswap_buf": "WORD_SWAP"})
    for name, kind in FUNCTIONS[unit].items():
        start, _ = body(text, name)
        macro = "HF_ROOT" if kind == "FRAME_E" else "HF_SCOPE"
        tap = f"\n    {macro}({kind});"
        if mode == "capture" and kind == "LENGTH_MODEL":
            tap += "\n    HFCapture capture __attribute__((cleanup(hf_save_table))) = {dst, stats, stats_size, skip0};"
        text = text[:start + 1] + tap + text[start + 1:]
    prefix = '#define HF_MINIMAL ' + str(int(mode == "whole")) + '\n#include "hf_measure.h"\n'
    if mode == "capture" and unit == "huffman":
        prefix += '#include "capture.h"\n'
    return prefix + text
