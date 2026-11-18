/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#ifndef VIVE_FFV1_ROWS_ADAPTER_H
#define VIVE_FFV1_ROWS_ADAPTER_H
#include "ffv1_rows_vive.h"

_Static_assert(sizeof(VlcState) == 8 && offsetof(VlcState, error_sum) == 0 && offsetof(VlcState, drift) == 4
               && offsetof(VlcState, bias) == 6 && offsetof(VlcState, count) == 7, "FFV1 context field layout");

static inline int vive_ffv1_put_line(FFV1Context *f, FFV1SliceContext *sc, PlaneContext *p,
                                     const uint8_t *row, const uint8_t *top, const uint8_t *older,
                                     int w, int cell, int bits)
{
    PutBitContext *pb = &sc->pb;
    int start = put_bits_count(pb);
    uint8_t *buffer = pb->buf;
    size_t capacity = pb->buf_end - buffer;
    size_t row_bytes = ((size_t)w + 2) * cell;
    uint64_t end, next, symbols;

    /* Materialize the shared last byte, then restore the native word cache at
     * exactly the returned bit position. No FFV1 codes are computed here. */
    flush_put_bits(pb);
    if (!vive_ffv1_line_put(row - 2*cell, row_bytes, top - cell, row_bytes, older, (size_t)w*cell,
                            (const uint8_t *)f->quant_tables[p->quant_table_index], sizeof(f->quant_tables[0]),
                            (uint8_t *)p->vlc_state, p->context_count*sizeof(VlcState), buffer, capacity,
                            w, cell, HAVE_BIGENDIAN, bits, start, sc->run_index, &end, &next, &symbols)) {
        sc->rice_refused = 2;
        return AVERROR_INVALIDDATA;
    }
    init_put_bits(pb, buffer, capacity);
    skip_put_bytes(pb, end >> 3);
    if (end & 7)
        put_bits(pb, end & 7, buffer[end >> 3] >> (8-(end & 7)));
    sc->run_index = next;
    return 0;
}

static inline int vive_ffv1_get_line(FFV1Context *f, FFV1SliceContext *sc, PlaneContext *p, GetBitContext *gb,
                                     uint8_t *row, const uint8_t *top, int w, int cell, int bits)
{
    uint64_t end, next, symbols, complete;
    int start = get_bits_count(gb);
    size_t row_bytes = ((size_t)w + 2) * cell;
    if (!vive_ffv1_packet_line_get(row-2*cell,row_bytes,top-cell,row_bytes,
                    (const uint8_t *)f->quant_tables[p->quant_table_index],sizeof(f->quant_tables[0]),
                    (uint8_t *)p->vlc_state,p->context_count*sizeof(VlcState),gb->buffer,
                    (size_t)get_bits_bytesize(gb, 1) + AV_INPUT_BUFFER_PADDING_SIZE, w,cell,HAVE_BIGENDIAN,bits,
                    start,gb->size_in_bits,VIVE_FFV1_INDEX_LIMIT(gb),sc->run_index,&end,&next,&symbols,&complete)) {
        sc->rice_refused = 2;
        return AVERROR_INVALIDDATA;
    }
    skip_bits_long(gb, end-start);
    sc->run_index = next;
    return complete ? 0 : AVERROR_INVALIDDATA;
}
#endif
