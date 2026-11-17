/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "mkv_compression.h"

typedef struct MkvContentEncoding {
    MatroskaTrackEncoding *encoding;
    MatroskaTrack *track;
    char **key;
    void *log;
    uint8_t *before;
} MkvContentEncoding;

static MkvContentEncoding *mkv_enc(uint64_t host)
{
    return (MkvContentEncoding *)(uintptr_t)host;
}

bool ff_vive_mkv_enc_fields(uint64_t host, uint64_t *kind, uint64_t *scope, uint64_t *algorithm,
                            uint64_t *prefix, uint64_t *key, uint64_t *size)
{
    MkvContentEncoding *e = mkv_enc(host);
    *kind = e->encoding->type;
    *scope = e->encoding->scope;
    *algorithm = e->encoding->compression.algo;
    *prefix = e->encoding->compression.settings.size;
    *key = e->encoding->encryption.key_id.size;
    *size = e->track->codec_priv.size;
    return true;
}

bool ff_vive_mkv_enc_key(uint64_t host, uint64_t capacity, uint64_t *ok)
{
    MkvContentEncoding *e = mkv_enc(host);
    EbmlBin *key = &e->encoding->encryption.key_id;
    *e->key = av_malloc(capacity);
    *ok = !!*e->key;
    if (*ok) av_base64_encode(*e->key, capacity, key->data, key->size);
    return true;
}

bool ff_vive_mkv_enc_reset_scope(uint64_t host) { mkv_enc(host)->encoding->scope = 0; return true; }

bool ff_vive_mkv_enc_log(uint64_t host, uint64_t event)
{
    void *log = mkv_enc(host)->log;
    if (!event) av_log(log, AV_LOG_ERROR, "Multiple combined encodings not supported\n");
    else if (event == 1) av_log(log, AV_LOG_ERROR, "Unsupported encoding type\n");
    else av_log(log, AV_LOG_ERROR, "Failed to decode codec private data\n");
    return true;
}

bool ff_vive_mkv_enc_decode(uint64_t host, uint64_t *status)
{
    MkvContentEncoding *e = mkv_enc(host);
    EbmlBin *data = &e->track->codec_priv;
    e->before = data->data;
    *status = matroska_decode_buffer(&data->data, &data->size, e->track);
    return true;
}

bool ff_vive_mkv_enc_erase(uint64_t host)
{
    EbmlBin *data = &mkv_enc(host)->track->codec_priv;
    data->data = NULL;
    data->size = 0;
    return true;
}

bool ff_vive_mkv_enc_changed(uint64_t host, uint64_t *different, uint64_t *present)
{
    MkvContentEncoding *e = mkv_enc(host);
    *different = e->before != e->track->codec_priv.data;
    *present = !!e->track->codec_priv.data;
    return true;
}

bool ff_vive_mkv_enc_unref(uint64_t host)
{
    av_buffer_unref(&mkv_enc(host)->track->codec_priv.buf);
    return true;
}

bool ff_vive_mkv_enc_adopt(uint64_t host, uint64_t *ok)
{
    EbmlBin *data = &mkv_enc(host)->track->codec_priv;
    data->buf = av_buffer_create(data->data, data->size + AV_INPUT_BUFFER_PADDING_SIZE, NULL, NULL, 0);
    *ok = !!data->buf;
    return true;
}

bool ff_vive_mkv_enc_free(uint64_t host)
{
    EbmlBin *data = &mkv_enc(host)->track->codec_priv;
    av_freep(&data->data);
    data->size = 0;
    return true;
}

bool ff_vive_mkv_enc_schedule(uint64_t host, uint64_t needs)
{
    mkv_enc(host)->track->needs_decoding = needs;
    return true;
}
