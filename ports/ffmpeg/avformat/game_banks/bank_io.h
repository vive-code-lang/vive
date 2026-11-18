/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_game_banks.h>

bool ff_vive_bank_try_audio(uint64_t ref, uint64_t *present)
{
    *present = ff_vive_psx_new_audio(ref);
    return true;
}

bool ff_vive_bank_read16le(uint64_t ref, uint64_t *word)
{
    *word = avio_rl16(psx_input(ref)->format->pb);
    return true;
}

bool ff_vive_bank_unsupported(uint64_t ref, uint64_t reason, uint64_t value)
{
    PsxInput *input = psx_input(ref);
    avpriv_request_sample(input->format, reason ? "format 0x%X" : "version %d", (unsigned)value);
    input->error = AVERROR_PATCHWELCOME;
    return true;
}

bool ff_vive_bank_save(uint64_t ref, uint64_t word)
{
    *(uint64_t *)psx_input(ref)->format->priv_data = word;
    return true;
}

bool ff_vive_bank_load(uint64_t ref, uint64_t *word)
{
    *word = *(uint64_t *)psx_input(ref)->format->priv_data;
    return true;
}

bool ff_vive_bank_read_slab(uint64_t ref, uint8_t *dst, size_t length)
{
    avio_read(psx_input(ref)->format->pb, dst, length);
    return true;
}

bool ff_vive_bank_invalid_rate(uint64_t ref, uint64_t rate)
{
    av_log(psx_input(ref)->format, AV_LOG_ERROR, "Invalid sample rate: %d\n", (int)rate);
    return true;
}

bool ff_vive_bank_coefficients(uint64_t ref, uint64_t size)
{
    return ff_alloc_extradata(psx_input(ref)->stream->codecpar, size) >= 0;
}

bool ff_vive_bank_copy_coefficients(uint64_t ref, uint64_t offset, const uint8_t *src, size_t length)
{
    memcpy(psx_input(ref)->stream->codecpar->extradata + offset, src, length);
    return true;
}

bool ff_vive_bank_samples(uint64_t ref, uint64_t *samples)
{
    *samples = psx_input(ref)->stream->duration;
    return true;
}

bool ff_vive_bank_invalid_status(uint64_t *status)
{
    *status = AVERROR_INVALIDDATA;
    return true;
}
