/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <stdbool.h>
#include <stdint.h>

bool vt_input_open(uint64_t *out);
bool vt_input_streams(uint64_t input, uint64_t *count);
bool vt_stream_video(uint64_t input, uint64_t index, uint64_t *video);
bool vt_input_close(uint64_t input);
bool vt_decoder_open(uint64_t input, uint64_t index, uint64_t *out);
bool vt_decoder_close(uint64_t decoder);
bool vt_output_open(uint64_t *out);
bool vt_output_close(uint64_t output);
bool vt_packet_alloc(uint64_t *out);
bool vt_frame_alloc(uint64_t *out);
bool vt_read(uint64_t input, uint64_t packet, uint64_t *stream, uint64_t *why);
bool vt_send(uint64_t decoder, uint64_t packet, uint64_t *why);
bool vt_send_eof(uint64_t decoder, uint64_t *why);
bool vt_receive(uint64_t decoder, uint64_t frame, uint64_t *why);
bool vt_write(uint64_t output, uint64_t frame, uint64_t pixfmt);
bool vt_packet_unref(uint64_t packet);
bool vt_frame_unref(uint64_t frame);
bool vt_packet_free(uint64_t packet);
bool vt_frame_free(uint64_t frame);

struct Decode {
    uint64_t decoder, frame, output;
    uint64_t pixfmt, limit, count;
};

enum Received { WROTE, AT_LIMIT, AGAIN, END, ERROR };

static enum Received receive_one(struct Decode *d)
{
    uint64_t why;
    if (!vt_receive(d->decoder, d->frame, &why))
        return why == 0 ? END : why == 1 ? AGAIN : ERROR;

    bool wrote = vt_write(d->output, d->frame, d->pixfmt);
    if (!vt_frame_unref(d->frame) || !wrote)
        return ERROR;
    return ++d->count == d->limit ? AT_LIMIT : WROTE;
}

static enum Received receive_ready(struct Decode *d)
{
    enum Received result;
    do {
        result = receive_one(d);
    } while (result == WROTE);
    return result;
}

static bool submit(struct Decode *d, uint64_t packet)
{
    uint64_t why;
    while (!vt_send(d->decoder, packet, &why)) {
        if (why != 1) {
            receive_ready(d);
            return false;
        }
        enum Received result = receive_one(d);
        if (result != WROTE)
            return result == AT_LIMIT;
    }
    return true;
}

static bool finish(struct Decode *d)
{
    enum Received result = receive_ready(d);
    if (result != AGAIN)
        return result == AT_LIMIT || result == END;

    uint64_t why;
    while (!vt_send_eof(d->decoder, &why)) {
        if (why != 1)
            return false;
        result = receive_one(d);
        if (result != WROTE)
            return result == AT_LIMIT;
    }
    result = receive_ready(d);
    return result == AT_LIMIT || result == END;
}

static bool decode(struct Decode *d, uint64_t input, uint64_t video, uint64_t packet)
{
    while (d->count < d->limit) {
        uint64_t stream, why;
        if (!vt_read(input, packet, &stream, &why)) {
            if (why == 0)
                return finish(d);
            if (why == 1)
                continue;
            receive_ready(d);
            return false;
        }
        bool ok = stream != video || submit(d, packet);
        if (!vt_packet_unref(packet) || !ok)
            return false;
    }
    return true;
}

bool vive_transcode(uint64_t pixfmt, uint64_t limit, uint64_t *frames)
{
    struct Decode d = { .pixfmt = pixfmt, .limit = limit };
    uint64_t input, streams, video, packet;
    bool ok = false;
    if (pixfmt > 1 || !vt_input_open(&input))
        return false;
    if (!vt_input_streams(input, &streams))
        goto close_input;
    for (video = 0; video < streams; ++video) {
        uint64_t is_video;
        if (!vt_stream_video(input, video, &is_video))
            goto close_input;
        if (is_video)
            break;
    }
    if (video == streams || !vt_decoder_open(input, video, &d.decoder))
        goto close_input;
    if (!vt_output_open(&d.output))
        goto close_decoder;
    if (!limit) {
        ok = true;
        goto close_output;
    }
    if (!vt_packet_alloc(&packet))
        goto close_output;
    if (!vt_frame_alloc(&d.frame))
        goto free_packet;

    ok = decode(&d, input, video, packet);
    if (!vt_frame_free(d.frame))
        ok = false;
free_packet:
    if (!vt_packet_free(packet))
        ok = false;
close_output:
    if (!vt_output_close(d.output))
        ok = false;
close_decoder:
    if (!vt_decoder_close(d.decoder))
        ok = false;
close_input:
    if (!vt_input_close(input))
        ok = false;
    if (ok)
        *frames = d.count;
    return ok;
}
