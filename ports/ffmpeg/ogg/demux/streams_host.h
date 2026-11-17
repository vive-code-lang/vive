/* SPDX-License-Identifier: LGPL-2.1-or-later */
bool ff_vive_ogg_codec_word(uint64_t table, uint64_t index, uint64_t at,
                            uint64_t *size, uint64_t *value)
{
    const struct ogg_codec *codec = ((const struct ogg_codec * const *)(uintptr_t)table)[index];
    uint8_t tail[8] = { 0 };
    *size = codec->magicsize;
    if (*size - at >= sizeof(tail)) {
        *value = AV_RL64(codec->magic + at);
    } else {
        memcpy(tail, codec->magic + at, *size - at);
        *value = AV_RL64(tail);
    }
    return true;
}
