/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <stdbool.h>
#include <stdint.h>

bool ve_input_open(uint64_t *input);
bool ve_input_info(uint64_t input, uint64_t *width, uint64_t *height,
                   uint64_t *yuv420p, uint64_t *progressive,
                   uint64_t *fps_num, uint64_t *fps_den);
bool ve_encoder_open(uint64_t input, uint64_t *encoder);
bool ve_output_new(uint64_t *output);
bool ve_header(uint64_t encoder, uint64_t output);
bool ve_frame_new(uint64_t *frame);
bool ve_packet_new(uint64_t *packet);
bool ve_read(uint64_t input, uint64_t frame, uint64_t *why);
bool ve_send(uint64_t encoder, uint64_t frame, uint64_t *why);
bool ve_flush(uint64_t encoder, uint64_t *why);
bool ve_receive(uint64_t encoder, uint64_t packet, uint64_t *why);
bool ve_frame_unref(uint64_t frame);
bool ve_write(uint64_t output, uint64_t packet);
bool ve_trailer(uint64_t output);
bool ve_frame_free(uint64_t frame);
bool ve_packet_free(uint64_t packet);
bool ve_output_close(uint64_t output);
bool ve_encoder_close(uint64_t encoder);
bool ve_input_close(uint64_t input);

struct Encode {
    uint64_t encoder, output, frame, packet;
    uint64_t frames, packets;
};

enum PacketResult { WROTE_PACKET, ENDED, FAILED };

static enum PacketResult write_next_packet(struct Encode *s)
{
    uint64_t why;
    if (!ve_receive(s->encoder, s->packet, &why))
        return why == 0 ? ENDED : FAILED;
    if (!ve_write(s->output, s->packet))
        return FAILED;
    ++s->packets;
    return WROTE_PACKET;
}

static bool submit(struct Encode *s, bool flush)
{
    uint64_t why;
    while (!(flush ? ve_flush(s->encoder, &why) : ve_send(s->encoder, s->frame, &why))) {
        if (why != 1 || write_next_packet(s) != WROTE_PACKET)
            return false;
    }
    return true;
}

static bool encode(struct Encode *s, uint64_t input, uint64_t limit)
{
    bool input_ok = true;
    while (s->frames < limit) {
        uint64_t why;
        if (!ve_read(input, s->frame, &why)) {
            if (why == 1)
                continue;
            input_ok = why == 0;
            break;
        }
        bool accepted = submit(s, false);
        if (!ve_frame_unref(s->frame) || !accepted)
            return false;
        ++s->frames;
    }
    if (!submit(s, true))
        return false;
    enum PacketResult result;
    do {
        result = write_next_packet(s);
    } while (result == WROTE_PACKET);
    return result == ENDED && input_ok;
}

bool vive_encode_mpeg4(uint64_t frame_limit, uint64_t *frames, uint64_t *packets)
{
    struct Encode s = {0};
    uint64_t input, width, height, yuv420p, progressive, fps_num, fps_den;
    bool ok = false;
    if (!ve_input_open(&input))
        return false;
    if (!ve_input_info(input, &width, &height, &yuv420p, &progressive, &fps_num, &fps_den) ||
        !width || !height || !yuv420p || !progressive || !fps_num || !fps_den)
        goto close_input;
    if (!ve_encoder_open(input, &s.encoder))
        goto close_input;
    if (!ve_output_new(&s.output))
        goto close_encoder;
    if (!ve_header(s.encoder, s.output))
        goto close_output;
    if (!ve_frame_new(&s.frame))
        goto trailer;
    if (!ve_packet_new(&s.packet))
        goto free_frame;

    ok = encode(&s, input, frame_limit);
    if (!ve_packet_free(s.packet))
        ok = false;
free_frame:
    if (!ve_frame_free(s.frame))
        ok = false;
trailer:
    if (!ve_trailer(s.output))
        ok = false;
close_output:
    if (!ve_output_close(s.output))
        ok = false;
close_encoder:
    if (!ve_encoder_close(s.encoder))
        ok = false;
close_input:
    if (!ve_input_close(input))
        ok = false;
    if (ok) {
        *frames = s.frames;
        *packets = s.packets;
    }
    return ok;
}
