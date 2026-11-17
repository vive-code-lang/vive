/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_rtmp_packets.h>

static void amf_scalar(uint8_t **dst, size_t capacity, unsigned kind, uint64_t value)
{
    uint64_t consumed = 0;
    vive_amf_write_scalar(*dst, capacity, kind, value, &consumed);
    *dst += consumed;
}
void ff_amf_write_bool(uint8_t **dst, int val)
{
    amf_scalar(dst, 2, AMF_DATA_TYPE_BOOL, val);
}
void ff_amf_write_number(uint8_t **dst, double val)
{
    amf_scalar(dst, 9, AMF_DATA_TYPE_NUMBER, av_double2int(val));
}
void ff_amf_write_array_start(uint8_t **dst, uint32_t length)
{
    amf_scalar(dst, 5, AMF_DATA_TYPE_ARRAY, length);
}
void ff_amf_write_null(uint8_t **dst)
{
    amf_scalar(dst, 1, AMF_DATA_TYPE_NULL, 0);
}
void ff_amf_write_object_start(uint8_t **dst)
{
    amf_scalar(dst, 1, AMF_DATA_TYPE_OBJECT, 0);
}
void ff_amf_write_object_end(uint8_t **dst)
{
    amf_scalar(dst, 3, AMF_DATA_TYPE_OBJECT_END, 0);
}

static void amf_text(uint8_t **dst, const char *a, const char *b, unsigned tagged)
{
    size_t first = a ? strlen(a) : 0, second = b ? strlen(b) : 0;
    uint64_t consumed = 0;
    vive_amf_write_text(*dst, first + second + 2 + tagged, (const uint8_t *)a, first,
                        (const uint8_t *)b, second, tagged, &consumed);
    *dst += consumed;
}
void ff_amf_write_string(uint8_t **dst, const char *str)
{
    amf_text(dst, str, NULL, 1);
}
void ff_amf_write_string2(uint8_t **dst, const char *a, const char *b)
{
    amf_text(dst, a, b, 1);
}
void ff_amf_write_field_name(uint8_t **dst, const char *str)
{
    amf_text(dst, str, NULL, 0);
}
static int read_amf_text(GetByteContext *bc, uint8_t *str, int cap, int *length, int typed)
{
    uint64_t status, next, amount, truncated;
    if (!vive_amf_read_text(bc->buffer, bytestream2_get_bytes_left(bc), str, FFMAX(cap, 0), typed,
                            AVERROR_INVALIDDATA, AVERROR(EINVAL), &status, &next, &amount, &truncated))
        return AVERROR_BUG;
    bc->buffer += next;
    if ((int)status == 0) {
        *length = amount;
        if (truncated)
            av_log(NULL, AV_LOG_WARNING, "Unable to read as many bytes as AMF string signaled\n");
    }
    return status;
}
int ff_amf_get_string(GetByteContext *bc, uint8_t *str, int cap, int *length)
{
    return read_amf_text(bc, str, cap, length, 0);
}
int ff_amf_read_string(GetByteContext *bc, uint8_t *str, int cap, int *length)
{
    return read_amf_text(bc, str, cap, length, 1);
}
static int read_amf_scalar(GetByteContext *bc, int kind, uint64_t *bits)
{
    uint64_t status, next;
    if (!vive_amf_read_scalar(bc->buffer, bytestream2_get_bytes_left(bc), kind, AVERROR_INVALIDDATA,
                              &status, &next, bits))
        return AVERROR_BUG;
    bc->buffer += next;
    return status;
}
int ff_amf_read_number(GetByteContext *bc, double *val)
{
    uint64_t bits;
    int status = read_amf_scalar(bc, AMF_DATA_TYPE_NUMBER, &bits);
    if (!status)
        *val = av_int2double(bits);
    return status;
}
int ff_amf_read_null(GetByteContext *bc)
{
    uint64_t unused;
    return read_amf_scalar(bc, AMF_DATA_TYPE_NULL, &unused);
}
int ff_amf_tag_size(const uint8_t *data, const uint8_t *end)
{
    uint64_t size;
    return data < end && vive_amf_tag_size(data, end - data, &size) ? (int)size : -1;
}
bool ff_vive_amf_number_text(uint64_t bits, uint8_t *dst, size_t capacity)
{
    snprintf((char *)dst, capacity, "%g", av_int2double(bits));
    return true;
}
int ff_amf_get_field_value(const uint8_t *data, const uint8_t *end, const uint8_t *name, uint8_t *dst, int cap)
{
    uint64_t status;
    return data < end && vive_amf_field(data, end - data, name, strlen((const char *)name), dst,
                                        FFMAX(cap, 0), &status) ? (int)status : -1;
}
int ff_amf_match_string(const uint8_t *data, int size, const char *str)
{
    uint64_t match;
    return vive_amf_text_matches(data, FFMAX(size, 0), (const uint8_t *)str, strlen(str), &match) && match;
}

typedef struct ViveAMFTrace {
    void *ctx;
    RTMPPacket *packet;
} ViveAMFTrace;

bool ff_vive_amf_trace_value(uint64_t ref, uint64_t event, uint64_t value)
{
#ifdef DEBUG
    void *ctx = ((ViveAMFTrace *)(uintptr_t)ref)->ctx;
    switch (event) {
    case 0: av_log(ctx, AV_LOG_DEBUG, " number %g\n", av_int2double(value)); break;
    case 1: av_log(ctx, AV_LOG_DEBUG, " bool %d\n", (int)value); break;
    case 3: av_log(ctx, AV_LOG_DEBUG, " {\n"); break;
    case 4: av_log(ctx, AV_LOG_DEBUG, " }\n"); break;
    case 5: av_log(ctx, AV_LOG_DEBUG, " NULL\n"); break;
    case 7: av_log(ctx, AV_LOG_DEBUG, "Window acknowledgement size = %d\n", (int)value); break;
    case 8: av_log(ctx, AV_LOG_DEBUG, "Set Peer BW = %d\n", (int)value); break;
    case 9: av_log(ctx, AV_LOG_DEBUG, " %02X", (unsigned)value); break;
    case 10: av_log(ctx, AV_LOG_DEBUG, "\n"); break;
    }
#endif
    return true;
}
bool ff_vive_amf_trace_text(uint64_t ref, uint64_t event, const uint8_t *text, size_t length)
{
#ifdef DEBUG
    ViveAMFTrace *q = (ViveAMFTrace *)(uintptr_t)ref;
    RTMPPacket *p = q->packet;
    if (!event)
        av_log(q->ctx, AV_LOG_DEBUG, "RTMP packet type '%.*s'(%d) for channel %d, timestamp %d, extra field %d size %d\n",
               (int)length, text, p->type, p->channel_id, p->timestamp, p->extra, p->size);
    else
        av_log(q->ctx, AV_LOG_DEBUG, event == 1 ? " string '%.*s'\n" : "  %.*s: ", (int)length, text);
#endif
    return true;
}
#ifdef DEBUG
void ff_rtmp_packet_dump(void *ctx, RTMPPacket *packet)
{
    ViveAMFTrace trace = { ctx, packet };
    uint8_t name[64];
    vive_amf_dump_packet((uintptr_t)&trace, packet->data, packet->size, packet->type, name, sizeof(name));
}
#endif
