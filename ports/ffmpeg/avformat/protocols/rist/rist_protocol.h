/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_rist.h>

typedef struct ViveRIST {
    URLContext *h;
    const char *uri;
    struct rist_peer_config *config;
    struct rist_data_block *received;
    uint8_t *dst;
    const uint8_t *src;
    int size;
} ViveRIST;
#define RIST_JOB ((ViveRIST *)(uintptr_t)ref)
#define RIST_STATE ((RISTContext *)RIST_JOB->h->priv_data)

bool ff_vive_rist_logging(uint64_t ref, uint64_t *result)
{
    RISTContext *s = RIST_STATE;
    struct rist_logging_settings *cfg = &s->logging_settings;
    *cfg = (struct rist_logging_settings)LOGGING_SETTINGS_INITIALIZER;
    *result = rist_logging_set(&cfg, s->log_level, log_cb, RIST_JOB->h, NULL, NULL);
    return true;
}
bool ff_vive_rist_create(uint64_t ref, uint64_t writing, uint64_t *result)
{
    RISTContext *s = RIST_STATE;
    *result = writing ? rist_sender_create(&s->ctx, s->profile, 0, &s->logging_settings)
                      : rist_receiver_create(&s->ctx, s->profile, &s->logging_settings);
    return true;
}
bool ff_vive_rist_defaults(uint64_t ref, uint64_t *result)
{
    *result = rist_peer_config_defaults_set(RIST_JOB->config);
    return true;
}
bool ff_vive_rist_parse(uint64_t ref, uint64_t *result)
{
    *result = rist_parse_address2(RIST_JOB->uri, &RIST_JOB->config);
    return true;
}
bool ff_vive_rist_fifo(uint64_t ref, uint64_t *result)
{
    *result = rist_receiver_set_output_fifo_size(RIST_STATE->ctx, RIST_STATE->fifo_size);
    return true;
}
bool ff_vive_rist_settings(uint64_t ref, uint64_t *bits, uint64_t *supplied, uint64_t *peer, uint64_t *present)
{
    *bits = RIST_STATE->encryption;
    *supplied = RIST_STATE->secret != NULL;
    *peer = RIST_JOB->config->key_size;
    *present = !!RIST_JOB->config->secret[0];
    return true;
}
bool ff_vive_rist_secret(uint64_t ref)
{
    av_strlcpy(RIST_JOB->config->secret, RIST_STATE->secret, RIST_MAX_STRING_SHORT);
    return true;
}
bool ff_vive_rist_key(uint64_t ref, uint64_t bits)
{
    RIST_JOB->config->key_size = bits;
    return true;
}
bool ff_vive_rist_recovery(uint64_t ref, uint64_t time)
{
    RIST_JOB->config->recovery_length_min = RIST_JOB->config->recovery_length_max = time;
    return true;
}
bool ff_vive_rist_max(uint64_t ref, uint64_t size)
{
    RIST_JOB->h->max_packet_size = size;
    return true;
}
bool ff_vive_rist_peer(uint64_t ref, uint64_t *result)
{
    *result = rist_peer_create(RIST_STATE->ctx, &RIST_STATE->peer, RIST_JOB->config);
    return true;
}
bool ff_vive_rist_start(uint64_t ref, uint64_t *result)
{
    *result = rist_start(RIST_STATE->ctx);
    return true;
}
bool ff_vive_rist_release(uint64_t ref, uint64_t *result)
{
    RISTContext *s = RIST_STATE;
    s->peer = NULL;
    *result = s->ctx ? rist_destroy(s->ctx) : 0;
    s->ctx = NULL;
    return true;
}
bool ff_vive_rist_notice(uint64_t ref, uint64_t kind)
{
    av_log(RIST_JOB->h, AV_LOG_ERROR, "%s", kind == 0 ? "secret is mandatory if encryption is enabled\n" :
           "Fifo buffer overrun. To avoid, increase fifo_size option. To survive in such case, use overrun_nonfatal option\n");
    return true;
}
bool ff_vive_rist_receive(uint64_t ref, uint64_t interval, uint64_t *status, uint64_t *length, uint64_t *overflow)
{
    ViveRIST *q = RIST_JOB;
    int n = rist_receiver_data_read2(RIST_STATE->ctx, &q->received, interval);
    *status = n;
    *length = n > 0 ? q->received->payload_len : 0;
    *overflow = n > 0 && (q->received->flags & RIST_DATA_FLAGS_OVERFLOW);
    return true;
}
bool ff_vive_rist_copy(uint64_t ref, uint64_t length)
{
    memcpy(RIST_JOB->dst, RIST_JOB->received->payload, length);
    return true;
}
bool ff_vive_rist_free_block(uint64_t ref)
{
    rist_receiver_data_block_free2(&RIST_JOB->received);
    return true;
}
bool ff_vive_rist_send(uint64_t ref, uint64_t *status)
{
    struct rist_data_block out = { .payload = RIST_JOB->src, .payload_len = RIST_JOB->size };
    *status = rist_sender_data_write(RIST_STATE->ctx, &out);
    return true;
}

static int librist_open(URLContext *h, const char *uri, int flags)
{
    RISTContext *s = h->priv_data;
    ViveRIST q = { .h = h, .uri = uri, .config = &s->peer_config };
    uint64_t status;
    return vive_url_rist_open((uintptr_t)&q, flags & AVIO_FLAG_READ, flags & AVIO_FLAG_WRITE, s->packet_size,
                              MAX_PAYLOAD_SIZE, s->buffer_size, AVERROR(EINVAL), RIST_ERR_MALLOC,
                              AVERROR(ENOMEM), AVERROR_EXTERNAL, &status) ? (int)status : AVERROR_BUG;
}
static int librist_close(URLContext *h)
{
    ViveRIST q = { .h = h };
    uint64_t status;
    return vive_url_rist_close((uintptr_t)&q, RIST_ERR_MALLOC, AVERROR(ENOMEM), AVERROR_EXTERNAL,
                               &status) ? (int)status : AVERROR_BUG;
}
static int librist_read(URLContext *h, uint8_t *buf, int size)
{
    RISTContext *s = h->priv_data;
    ViveRIST q = { .h = h, .dst = buf };
    uint64_t status;
    return vive_url_rist_read((uintptr_t)&q, FFMAX(size, 0), MAX_PAYLOAD_SIZE, s->overrun_nonfatal, POLLING_TIME,
                              AVERROR(EAGAIN), AVERROR(EIO), RIST_ERR_MALLOC, AVERROR(ENOMEM), AVERROR_EXTERNAL,
                              &status) ? (int)status : AVERROR_BUG;
}
static int librist_write(URLContext *h, const uint8_t *buf, int size)
{
    ViveRIST q = { .h = h, .src = buf, .size = size };
    uint64_t status;
    return vive_url_rist_write((uintptr_t)&q, RIST_ERR_MALLOC, AVERROR(ENOMEM), AVERROR_EXTERNAL,
                               &status) ? (int)status : AVERROR_BUG;
}
