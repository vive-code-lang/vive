/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include "libavcodec/aac/aacdec.c"
#include <inttypes.h>
#include <stdio.h>

static int (*new_element)(AACDecContext *, ChannelElement **, int);
static int (*new_buffer)(AVCodecContext *, AVFrame *, int);
static int allocations, fail_allocation, fail_buffer, buffer_calls, payloads, destroyed;

static int alloc_element(AACDecContext *ac, ChannelElement **element, int type)
{
    if (++allocations == fail_allocation)
        return AVERROR(ENOMEM);
    return new_element(ac, element, type);
}

static int alloc_buffer(AVCodecContext *avctx, AVFrame *frame, int flags)
{
    buffer_calls++;
    return fail_buffer ? AVERROR(EIO) : new_buffer(avctx, frame, flags);
}

static void destroy_payload(AVRefStructOpaque opaque, void *obj)
{
    printf("drop %u\n", *(uint8_t *)obj);
    destroyed++;
}

static void seed_payloads(OutputConfiguration *oc, int count, int first)
{
    for (int i = 0; i < oc->usac.nb_elems; i++)
        av_refstruct_unref(&oc->usac.elems[i].ext.pl_buf);
    oc->usac.nb_elems = count;
    for (int i = 0; i < count; i++) {
        uint8_t *p = av_refstruct_alloc_ext(1, 0, NULL, destroy_payload);
        av_assert0(p);
        *p = first + i;
        oc->usac.elems[i].ext.pl_buf = p;
        payloads++;
    }
}

/* Name live fields by element/side and output plane so pointer comparisons
 * are meaningful in two independently linked processes. */
static int element_index(AACDecContext *ac, const void *ptr, int single)
{
    for (int t = 0; t < 4; t++)
        for (int i = 0; i < MAX_ELEM_ID; i++) {
            ChannelElement *e = ac->che[t][i];
            if (!e)
                continue;
            int id = t * MAX_ELEM_ID + i;
            if (!single && ptr == e)
                return id;
            if (single && ptr == &e->ch[0])
                return 2 * id;
            if (single && ptr == &e->ch[1])
                return 2 * id + 1;
        }
    return -1;
}

static int plane_index(AVFrame *frame, SingleChannelElement *ch)
{
    if (!ch->output)
        return -3;
    if (ch->output == ch->ret_buf)
        return -2;
    if (frame && frame->buf[0])
        for (int i = 0; i < frame->ch_layout.nb_channels; i++)
            if ((void *)ch->output == frame->extended_data[i])
                return i;
    return -1;
}

static void snapshot(const char *name, AACDecContext *ac, int result)
{
    AVFrame *f = ac->frame;
    printf("%s result=%d alloc=%d buffers=%d", name, result, allocations, buffer_calls);
    if (f)
        printf(" frame=%d/%d/%d/%d", !!f->buf[0], f->nb_samples, f->ch_layout.nb_channels,
               f->extended_data != f->data);
    for (int k = 0; k < 2; k++) {
        OutputConfiguration *oc = &ac->oc[k];
        printf(" oc%d=%d/%d/%"PRIu64"/%d/%d", k, oc->status, oc->ch_layout.nb_channels,
               oc->ch_layout.order == AV_CHANNEL_ORDER_NATIVE ? oc->ch_layout.u.mask : 0,
               oc->layout_map_tags, oc->m4ac.ps);
        for (int i = 0; i < oc->usac.nb_elems; i++) {
            uint8_t *p = oc->usac.elems[i].ext.pl_buf;
            printf(" r%d:%d", p ? *p : -1, p ? av_refstruct_exclusive(p) : 0);
        }
    }
    for (int t = 0; t < 4; t++)
        for (int i = 0; i < MAX_ELEM_ID; i++) {
            ChannelElement *e = ac->che[t][i], *alias = ac->tag_che_map[t][i];
            if (e)
                printf(" e%d.%d=%d,%d", t, i, plane_index(f, &e->ch[0]), plane_index(f, &e->ch[1]));
            if (alias)
                printf(" a%d.%d=%d", t, i, element_index(ac, alias, 0));
        }
    for (int i = 0; i < MAX_CHANNELS; i++)
        if (ac->output_element[i])
            printf(" o%d=%d", i, element_index(ac, ac->output_element[i], 1));
    putchar('\n');
}

static void configure(const char *name, AACDecContext *ac,
                      uint8_t map[MAX_ELEM_ID * 4][3], int tags, int frame)
{
    int ret = ff_aac_output_configure(ac, map, tags, OC_TRIAL_FRAME, frame);
    snapshot(name, ac, ret);
}

int main(void)
{
    const AVCodec *codec = avcodec_find_decoder_by_name("aac");
    AVCodecContext *avctx = avcodec_alloc_context3(codec);
    uint8_t map[MAX_ELEM_ID * 4][3] = {
        { TYPE_SCE, 9, AAC_CHANNEL_FRONT }, { TYPE_CPE, 4, AAC_CHANNEL_BACK },
        { TYPE_CCE, 3, AAC_CHANNEL_CC }, { TYPE_LFE, 1, AAC_CHANNEL_LFE }
    };
    av_log_set_level(AV_LOG_QUIET);
    if (!avctx)
        return 1;
    avctx->sample_rate = 48000;
    if (avcodec_open2(avctx, codec, NULL) < 0)
        return 1;
    AACDecContext *ac = avctx->priv_data;
    new_element = ac->proc.sbr_ctx_alloc_init;
    ac->proc.sbr_ctx_alloc_init = alloc_element;
    new_buffer = avctx->get_buffer2;
    avctx->get_buffer2 = alloc_buffer;
    configure("missing-frame", ac, map, 4, 1);
    ac->frame = av_frame_alloc();
    av_assert0(ac->frame);
    snapshot("empty-frame", ac, frame_configure_elements(avctx));
    ac->output_channel_order = CHANNEL_ORDER_CODED;
    fail_allocation = 2;
    configure("sbr-after-sce", ac, map, 4, 0);
    fail_allocation = 0;
    fail_buffer = 1;
    configure("frame-after-layout", ac, map, 4, 1);
    fail_buffer = 0;
    snapshot("frame-retry", ac, frame_configure_elements(avctx));
    av_assert0(ac->frame->buf[0]);

    ac->output_channel_order = CHANNEL_ORDER_DEFAULT;
    ac->oc[1].m4ac.ps = 1;
    configure("mono-ps", ac, map, 1, 1);
    av_assert0(ac->frame->ch_layout.nb_channels == 2);
    ac->tag_che_map[TYPE_LFE][42] = ac->che[TYPE_SCE][0];
    ac->tag_che_map[TYPE_CCE][7] = ac->che[TYPE_SCE][0];
    map[0][2] = AAC_CHANNEL_OFF;
    configure("release-all-aliases", ac, map, 1, 0);
    av_assert0(!ac->tag_che_map[TYPE_LFE][42] && !ac->tag_che_map[TYPE_CCE][7]);
    snapshot("no-output-channels", ac, frame_configure_elements(avctx));

    ac->output_channel_order = CHANNEL_ORDER_CODED;
    ac->oc[1].m4ac.ps = 0;
    for (int i = 0; i <= MAX_ELEM_ID; i++) {
        map[i][0] = TYPE_CPE;
        map[i][1] = i % MAX_ELEM_ID;
        map[i][2] = AAC_CHANNEL_FRONT;
    }
    configure("coded-12", ac, map, 6, 1);
    av_assert0(ac->frame->extended_data != ac->frame->data);
    configure("remap-overflow", ac, map, MAX_ELEM_ID + 1, 0);
    map[MAX_CHANNELS / 2 - 1][0] = TYPE_SCE;
    configure("pair-after-63", ac, map, MAX_CHANNELS / 2 + 1, 0);
    map[MAX_CHANNELS / 2 - 1][0] = TYPE_CPE;
    configure("past-64", ac, map, MAX_CHANNELS / 2 + 1, 0);
    configure("coded-12-retry", ac, map, 6, 1);

    seed_payloads(&ac->oc[0], 3, 11);
    seed_payloads(&ac->oc[1], 2, 51);
    ac->oc[0].status = OC_TRIAL_PCE;
    ac->oc[1].status = OC_LOCKED;
    snapshot("save-locked", ac, push_output_configuration(ac));
    seed_payloads(&ac->oc[1], 3, 71);
    ac->oc[1].status = OC_TRIAL_FRAME;
    snapshot("preserve-previous", ac, push_output_configuration(ac));
    pop_output_configuration(ac);
    snapshot("restore", ac, 0);
    pop_output_configuration(ac);
    snapshot("already-locked", ac, 0);

    av_frame_free(&ac->frame);
    avcodec_free_context(&avctx);
    printf("released %d/%d payloads\n", destroyed, payloads);
    return destroyed != payloads;
}
