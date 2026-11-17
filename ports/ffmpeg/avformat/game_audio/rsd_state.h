/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <game_callbacks.h>

typedef struct RsdInput {
    uint64_t end;
} RsdInput;

bool ff_vive_rsd_save_end(uint64_t ref, uint64_t end)
{
    RsdInput *input = psx_input(ref)->format->priv_data;
    input->end = end;
    return true;
}

bool ff_vive_rsd_end(uint64_t ref, uint64_t *end)
{
    RsdInput *input = psx_input(ref)->format->priv_data;
    *end = input->end;
    return true;
}
