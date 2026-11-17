/* SPDX-License-Identifier: LGPL-2.1-or-later */
/* Inject symbol and numeric refusals at the generated scheduler's real ABI. */
#include <assert.h>
#include <stdio.h>
#include <string.h>
#include "host.h"

enum Fault { STRICT, INCOMPLETE, PADDED, CURSOR, PAIR, QUAD, NUMBER };
static enum Fault fault;
static int calls, cursor, publications, numeric_status;

bool vive_mp3_huff_try(const uint8_t *buf, size_t size, uint64_t pos, uint64_t limit,
                       uint64_t book, uint64_t *complete, uint64_t *next, uint64_t *values)
{
    ++calls;
    *complete = 1;
    *next = pos + 5;
    *values = 1;
    if (calls == 1 || fault == NUMBER)
        return true;
    switch (fault) {
    case STRICT: return false;
    case INCOMPLETE: *complete = 0; return true;
    case PADDED:
    case CURSOR: *complete = 0; *next = pos; *values = 0; return true;
    case PAIR: *values = 8207; return true;
    case QUAD: assert(book >= 32); *values = 254; return true;
    default: assert(0);
    }
}

bool vive_mp3_huff_padded(const uint8_t *buf, size_t size, uint64_t pos, uint64_t cap,
                          uint64_t book, uint64_t *next, uint64_t *values)
{
    if (fault == PADDED)
        return false;
    assert(fault == CURSOR);
    *values = 1;
    *next = pos - 1;
    return true;
}

static int set_cursor(ViveMpaEntropyHost *host, int pos)
{
    return cursor = pos;
}

static int publish(ViveMpaEntropyHost *host, const uint8_t *quant, int pairs)
{
    ++publications;
    assert(pairs == 288 && quant[0] == 1 && quant[1] == 0);
    for (int i = 2; i < 1152; ++i)
        assert(quant[i] == 0);
    return numeric_status;
}

int main(void)
{
    const ViveMpaEntropyOps ops = { .seek = set_cursor, .requant = publish };
    ViveMpaEntropyHost host = { &ops };
    uint8_t data[16] = {0}, quant[1152];
    for (int trial = 0; trial < 8; ++trial) {
        fault = trial < NUMBER ? trial : NUMBER;
        uint8_t regions[9] = {2,0,1};
        if (fault == QUAD || fault == NUMBER)
            regions[0] = 1;
        if (fault == NUMBER) {
            regions[3] = 31;
            regions[4] = 1;
            numeric_status = trial == NUMBER ? -1094995529 : -542398533;
        }
        cursor = 3;
        calls = publications = 0;
        memset(quant, 0xaa, sizeof(quant));
        uint64_t status;
        assert(vive_mpa_entropy_granule((uintptr_t)&host, data, sizeof(data), NULL, 0,
                                       regions, sizeof(regions), quant, sizeof(quant),
                                       3, 60, 64, 0, 0, 0, 0, 0, 0, &status));
        assert(cursor == 8);
        if (fault == NUMBER) {
            assert(calls == 1 && publications == 1 && (int)status == numeric_status);
        } else {
            assert(calls == 2 && publications == 0);
            assert(status == (fault == STRICT || fault == PADDED ? 1 : 2));
        }
    }
    puts("6 symbol refusals, 2 numeric refusals retained the last successful cursor");
}
