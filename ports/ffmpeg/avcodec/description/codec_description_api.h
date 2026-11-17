/* SPDX-License-Identifier: LGPL-2.1-or-later */
#include <vive_codec_description.h>
#define CD_WORD(p) ((uint64_t)(uintptr_t)(p))
#define CD_SIGN(n) ((uint64_t)(int64_t)(n))
#define CD_PTR(T,p) ((T *)(uintptr_t)(p))
#define CD_JOB(j) CD_PTR(CdOutput,j)
typedef struct CdOutput {
    AVCodecContext *codec;
    char *data;
    int capacity;
    AVBPrint print;
    char tag[AV_FOURCC_MAX_STRING_SIZE];
} CdOutput;
#include <codec_description_text.h>
#include <codec_description_fields.h>
bool ff_vive_cd_begin(uint64_t j)
{ CdOutput *o=CD_JOB(j);av_bprint_init_for_buffer(&o->print,o->data,o->capacity);return true; }
bool ff_vive_cd_head(uint64_t j,uint64_t *ch) { *ch=(uint8_t)CD_JOB(j)->data[0];return true; }
bool ff_vive_cd_set_head(uint64_t j,uint64_t ch) { CD_JOB(j)->data[0]=(char)ch;return true; }
bool ff_vive_cd_char(uint64_t j,uint64_t ch)
{ av_bprint_chars(&CD_JOB(j)->print,(char)ch,1);return true; }
bool ff_vive_cd_position(uint64_t j,uint64_t *n,uint64_t *capacity)
{ AVBPrint *p=&CD_JOB(j)->print;*n=p->len;*capacity=p->size;return true; }
bool ff_vive_cd_set_length(uint64_t j,uint64_t length)
{ AVBPrint *p=&CD_JOB(j)->print;p->len=(unsigned)length;p->str[p->len]=0;return true; }
bool ff_vive_cd_level(uint64_t *level) { *level=CD_SIGN(av_log_get_level());return true; }
bool ff_vive_cd_same(uint64_t a,uint64_t b,uint64_t *same)
{ *same=!strcmp(CD_PTR(const char,a),CD_PTR(const char,b));return true; }
bool ff_vive_cd_fourcc(uint64_t j,uint64_t tag,uint64_t *text)
{ *text=CD_WORD(av_fourcc_make_string(CD_JOB(j)->tag,(uint32_t)tag));return true; }
bool ff_vive_cd_separator(uint64_t j,uint64_t *text) { *text=CD_WORD(CD_JOB(j)->codec->dump_separator);return true; }
void avcodec_string(char *buf,int capacity,AVCodecContext *codec,int encode)
{
    CdOutput output;
    uint64_t written;
    output.codec=codec; output.data=buf; output.capacity=capacity;
    av_assert0(vive_cd_describe(CD_WORD(&output),CD_WORD(buf),CD_SIGN(capacity),CD_SIGN(encode),&written));
}
