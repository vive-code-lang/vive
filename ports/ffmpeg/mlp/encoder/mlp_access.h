/* SPDX-License-Identifier: LGPL-2.1-or-later */
bool mlpe_major_header(uint64_t job, uint8_t *dst, size_t size)
{
    write_major_sync((MLPEncodeContext *)(uintptr_t)job, dst, size);
    return true;
}

bool mlpe_stream_body(uint64_t job, uint8_t *dst, size_t size, uint64_t stream,
                      uint64_t restart, uint64_t *used)
{
    MLPEncodeContext *c = (MLPEncodeContext *)(uintptr_t)job;
    uint16_t n;
    write_substr(c, &c->s[stream], dst, size, restart, &n);
    *used = n;
    return true;
}

static int write_access_unit(MLPEncodeContext *c, uint8_t *dst, int size, int restart)
{
    uint8_t lengths[2 * MAX_SUBSTREAMS];
    uint64_t used;
    av_assert0(vive_mlp_write_unit((uintptr_t)c, dst, size, lengths, sizeof(lengths),
                                  c->num_substreams, restart, c->input_timing, &used));
    return used;
}
