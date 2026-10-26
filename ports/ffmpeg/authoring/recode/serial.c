/* SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception */
#include <stdbool.h>
#include <stdint.h>

bool vr_input_open(uint64_t *input);
bool vr_input_close(uint64_t input);
bool vt_input_streams(uint64_t input, uint64_t *count);
bool vt_stream_video(uint64_t input, uint64_t stream, uint64_t *video);
bool vt_decoder_open(uint64_t input, uint64_t stream, uint64_t *decoder);
bool vt_decoder_close(uint64_t decoder);
bool vt_packet_alloc(uint64_t *packet);
bool vt_packet_unref(uint64_t packet);
bool vt_packet_free(uint64_t packet);
bool vt_read(uint64_t input, uint64_t packet, uint64_t *stream, uint64_t *why);
bool vt_send(uint64_t decoder, uint64_t packet, uint64_t *why);
bool vt_send_eof(uint64_t decoder, uint64_t *why);
bool vr_receive(uint64_t decoder, uint64_t frame, uint64_t *why);

bool vr_encoder_open(uint64_t input, uint64_t stream, uint64_t *encoder);
bool vr_prepare(uint64_t encoder, uint64_t frame, uint64_t display_index);
bool vr_send(uint64_t encoder, uint64_t frame, uint64_t *why);
bool ve_frame_new(uint64_t *frame);
bool ve_packet_new(uint64_t *packet);
bool ve_frame_unref(uint64_t frame);
bool ve_frame_free(uint64_t frame);
bool ve_packet_free(uint64_t packet);
bool ve_receive(uint64_t encoder, uint64_t packet, uint64_t *why);
bool ve_flush(uint64_t encoder, uint64_t *why);
bool ve_encoder_close(uint64_t encoder);
bool ve_output_new(uint64_t *output);
bool ve_header(uint64_t encoder, uint64_t output);
bool ve_write(uint64_t output, uint64_t packet);
bool ve_trailer(uint64_t output);
bool ve_output_close(uint64_t output);

enum { END, AGAIN, ERROR };
enum Step { OK, SOURCE_ERROR, ENCODE_ERROR };

struct Recode {
    uint64_t input, stream, decoder, encoder, output;
    uint64_t compressed, frame, encoded;
    uint64_t limit, frames, packets;
};

static bool select_decoder(struct Recode *s)
{
    uint64_t count, video;
    if (!vt_input_streams(s->input, &count))
        return false;
    for (s->stream = 0; s->stream < count; ++s->stream) {
        if (!vt_stream_video(s->input, s->stream, &video))
            return false;
        if (video == 1)
            return vt_decoder_open(s->input, s->stream, &s->decoder);
    }
    return false;
}

static bool write_next(struct Recode *s, uint64_t *why)
{
    if (!ve_receive(s->encoder, s->encoded, why))
        return false;
    if (!ve_write(s->output, s->encoded)) {
        *why = ERROR;
        return false;
    }
    ++s->packets;
    return true;
}

static enum Step submit_frame(struct Recode *s)
{
    uint64_t why;
    if (!vr_prepare(s->encoder, s->frame, s->frames)) {
        ve_frame_unref(s->frame);
        return SOURCE_ERROR;
    }
    /* A refused send retains this decoded frame through an encoder write. */
    while (!vr_send(s->encoder, s->frame, &why)) {
        if (why != AGAIN || !write_next(s, &why)) {
            ve_frame_unref(s->frame);
            return ENCODE_ERROR;
        }
    }
    if (!ve_frame_unref(s->frame))
        return ENCODE_ERROR;
    ++s->frames;
    return OK;
}

static enum Step submit_packet(struct Recode *s)
{
    uint64_t why;
    enum Step result = OK;
    while (!vt_send(s->decoder, s->compressed, &why)) {
        if (why != AGAIN || !vr_receive(s->decoder, s->frame, &why)) {
            result = SOURCE_ERROR;
            break;
        }
        result = submit_frame(s);
        if (result != OK || s->frames == s->limit)
            break;
    }
    if (!vt_packet_unref(s->compressed) && result == OK)
        result = SOURCE_ERROR;
    return result;
}

/* Read out available pictures before sending NULL. A bounded run can end
   here even while the decoder still owns pictures beyond the frame cap. */
static enum Step finish_decoder(struct Recode *s, enum Step input_status)
{
    uint64_t why;
    bool flushed = false;
    while (s->frames < s->limit) {
        if (vr_receive(s->decoder, s->frame, &why)) {
            enum Step step = submit_frame(s);
            if (step != OK)
                return step;
        } else if (why == END) {
            break;
        } else if (why != AGAIN || flushed) {
            return SOURCE_ERROR;
        } else {
            while (!vt_send_eof(s->decoder, &why)) {
                if (why == END)
                    return input_status;
                if (why != AGAIN || !vr_receive(s->decoder, s->frame, &why))
                    return SOURCE_ERROR;
                enum Step step = submit_frame(s);
                if (step != OK)
                    return step;
                if (s->frames == s->limit)
                    return input_status;
            }
            flushed = true;
        }
    }
    return input_status;
}

static enum Step feed(struct Recode *s)
{
    uint64_t stream, why;
    while (s->frames < s->limit) {
        if (!vt_read(s->input, s->compressed, &stream, &why)) {
            if (why == AGAIN)
                continue;
            return finish_decoder(s, why == END ? OK : SOURCE_ERROR);
        }
        if (stream != s->stream) {
            if (!vt_packet_unref(s->compressed))
                return SOURCE_ERROR;
        } else {
            enum Step step = submit_packet(s);
            if (step != OK)
                return step;
        }
    }
    return OK;
}

static bool finish_encoder(struct Recode *s)
{
    uint64_t why;
    while (!ve_flush(s->encoder, &why)) {
        if (why != AGAIN || !write_next(s, &why))
            return false;
    }
    while (write_next(s, &why))
        ;
    return why == END;
}

static bool run_codecs(struct Recode *s)
{
    if (!vt_packet_alloc(&s->compressed))
        goto close_codecs;
    if (!ve_frame_new(&s->frame))
        goto free_compressed;
    if (!ve_packet_new(&s->encoded))
        goto free_frame;

    enum Step step = feed(s);
    bool ok = vt_decoder_close(s->decoder) && step == OK;
    /* Accepted pictures still drain on a demux/decoder/profile error. */
    if (step != ENCODE_ERROR && !finish_encoder(s))
        ok = false;
    if (!ve_encoder_close(s->encoder))
        ok = false;
    if (!ve_packet_free(s->encoded))
        ok = false;
    if (!ve_frame_free(s->frame))
        ok = false;
    if (!vt_packet_free(s->compressed))
        ok = false;
    return ok;

free_frame:
    ve_frame_free(s->frame);
free_compressed:
    vt_packet_free(s->compressed);
close_codecs:
    ve_encoder_close(s->encoder);
    vt_decoder_close(s->decoder);
    return false;
}

bool vive_recode_mpeg4(uint64_t limit, uint64_t *frames, uint64_t *packets)
{
    struct Recode s = {.limit = limit};
    bool ok = false;
    if (!vr_input_open(&s.input))
        return false;
    if (!select_decoder(&s))
        goto close_input;
    if (!vr_encoder_open(s.input, s.stream, &s.encoder))
        goto close_decoder;
    if (!ve_output_new(&s.output))
        goto close_encoder;
    if (!ve_header(s.encoder, s.output))
        goto abort_output;

    ok = run_codecs(&s);
    if (!ve_trailer(s.output))
        ok = false;
    if (!ve_output_close(s.output))
        ok = false;
    goto close_input;

abort_output:
    ve_output_close(s.output);
close_encoder:
    ve_encoder_close(s.encoder);
close_decoder:
    vt_decoder_close(s.decoder);
close_input:
    if (!vr_input_close(s.input))
        ok = false;
    if (ok) {
        *frames = s.frames;
        *packets = s.packets;
    }
    return ok;
}
