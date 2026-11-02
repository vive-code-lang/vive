#include <stdint.h>
#include <stdlib.h>
#include <stdio.h>
#include <libavutil/samplefmt.h>
static unsigned mask,trace;
static uint64_t calls[14];
static const char *names[]={"av_get_sample_fmt_name","av_get_sample_fmt","av_get_alt_sample_fmt","av_get_packed_sample_fmt","av_get_planar_sample_fmt","av_get_sample_fmt_string","av_get_bytes_per_sample","av_sample_fmt_is_planar","av_samples_get_buffer_size","av_samples_fill_arrays","av_samples_alloc","av_samples_alloc_array_and_samples","av_samples_copy","av_samples_set_silence"};
__attribute__((constructor)) static void select_provider(void) {
 const char *m=getenv("VIVE_SAMPLEFMT_STOCK_MASK"), *t=getenv("VIVE_SAMPLEFMT_TRACE");mask=m?strtoul(m,0,10):0;trace=t&&*t=='1';
}
__attribute__((destructor)) static void dump_counts(void) {
 if (trace) for(unsigned i=0;i<14;i++) fprintf(stderr,"SAMPLEFMT\t%s\t%lu\n",names[i],(unsigned long)calls[i]);
}
extern const char * __real_av_get_sample_fmt_name(enum AVSampleFormat fmt);
extern const char * diag_stock_av_get_sample_fmt_name(enum AVSampleFormat fmt);
const char * __wrap_av_get_sample_fmt_name(enum AVSampleFormat fmt) { if(trace) calls[0]++;return mask & 1 ? diag_stock_av_get_sample_fmt_name(fmt) : __real_av_get_sample_fmt_name(fmt); }
extern enum AVSampleFormat __real_av_get_sample_fmt(const char *name);
extern enum AVSampleFormat diag_stock_av_get_sample_fmt(const char *name);
enum AVSampleFormat __wrap_av_get_sample_fmt(const char *name) { if(trace) calls[1]++;return mask & 1 ? diag_stock_av_get_sample_fmt(name) : __real_av_get_sample_fmt(name); }
extern enum AVSampleFormat __real_av_get_alt_sample_fmt(enum AVSampleFormat fmt, int planar);
extern enum AVSampleFormat diag_stock_av_get_alt_sample_fmt(enum AVSampleFormat fmt, int planar);
enum AVSampleFormat __wrap_av_get_alt_sample_fmt(enum AVSampleFormat fmt, int planar) { if(trace) calls[2]++;return mask & 1 ? diag_stock_av_get_alt_sample_fmt(fmt, planar) : __real_av_get_alt_sample_fmt(fmt, planar); }
extern enum AVSampleFormat __real_av_get_packed_sample_fmt(enum AVSampleFormat fmt);
extern enum AVSampleFormat diag_stock_av_get_packed_sample_fmt(enum AVSampleFormat fmt);
enum AVSampleFormat __wrap_av_get_packed_sample_fmt(enum AVSampleFormat fmt) { if(trace) calls[3]++;return mask & 1 ? diag_stock_av_get_packed_sample_fmt(fmt) : __real_av_get_packed_sample_fmt(fmt); }
extern enum AVSampleFormat __real_av_get_planar_sample_fmt(enum AVSampleFormat fmt);
extern enum AVSampleFormat diag_stock_av_get_planar_sample_fmt(enum AVSampleFormat fmt);
enum AVSampleFormat __wrap_av_get_planar_sample_fmt(enum AVSampleFormat fmt) { if(trace) calls[4]++;return mask & 1 ? diag_stock_av_get_planar_sample_fmt(fmt) : __real_av_get_planar_sample_fmt(fmt); }
extern char * __real_av_get_sample_fmt_string(char *buf, int size, enum AVSampleFormat fmt);
extern char * diag_stock_av_get_sample_fmt_string(char *buf, int size, enum AVSampleFormat fmt);
char * __wrap_av_get_sample_fmt_string(char *buf, int size, enum AVSampleFormat fmt) { if(trace) calls[5]++;return mask & 1 ? diag_stock_av_get_sample_fmt_string(buf, size, fmt) : __real_av_get_sample_fmt_string(buf, size, fmt); }
extern int __real_av_get_bytes_per_sample(enum AVSampleFormat fmt);
extern int diag_stock_av_get_bytes_per_sample(enum AVSampleFormat fmt);
int __wrap_av_get_bytes_per_sample(enum AVSampleFormat fmt) { if(trace) calls[6]++;return mask & 1 ? diag_stock_av_get_bytes_per_sample(fmt) : __real_av_get_bytes_per_sample(fmt); }
extern int __real_av_sample_fmt_is_planar(enum AVSampleFormat fmt);
extern int diag_stock_av_sample_fmt_is_planar(enum AVSampleFormat fmt);
int __wrap_av_sample_fmt_is_planar(enum AVSampleFormat fmt) { if(trace) calls[7]++;return mask & 1 ? diag_stock_av_sample_fmt_is_planar(fmt) : __real_av_sample_fmt_is_planar(fmt); }
extern int __real_av_samples_get_buffer_size(int *line, int channels, int samples, enum AVSampleFormat fmt, int align);
extern int diag_stock_av_samples_get_buffer_size(int *line, int channels, int samples, enum AVSampleFormat fmt, int align);
int __wrap_av_samples_get_buffer_size(int *line, int channels, int samples, enum AVSampleFormat fmt, int align) { if(trace) calls[8]++;return mask & 2 ? diag_stock_av_samples_get_buffer_size(line, channels, samples, fmt, align) : __real_av_samples_get_buffer_size(line, channels, samples, fmt, align); }
extern int __real_av_samples_fill_arrays(uint8_t **data, int *line, const uint8_t *buf, int channels, int samples, enum AVSampleFormat fmt, int align);
extern int diag_stock_av_samples_fill_arrays(uint8_t **data, int *line, const uint8_t *buf, int channels, int samples, enum AVSampleFormat fmt, int align);
int __wrap_av_samples_fill_arrays(uint8_t **data, int *line, const uint8_t *buf, int channels, int samples, enum AVSampleFormat fmt, int align) { if(trace) calls[9]++;return mask & 2 ? diag_stock_av_samples_fill_arrays(data, line, buf, channels, samples, fmt, align) : __real_av_samples_fill_arrays(data, line, buf, channels, samples, fmt, align); }
extern int __real_av_samples_alloc(uint8_t **data, int *line, int channels, int samples, enum AVSampleFormat fmt, int align);
extern int diag_stock_av_samples_alloc(uint8_t **data, int *line, int channels, int samples, enum AVSampleFormat fmt, int align);
int __wrap_av_samples_alloc(uint8_t **data, int *line, int channels, int samples, enum AVSampleFormat fmt, int align) { if(trace) calls[10]++;return mask & 4 ? diag_stock_av_samples_alloc(data, line, channels, samples, fmt, align) : __real_av_samples_alloc(data, line, channels, samples, fmt, align); }
extern int __real_av_samples_alloc_array_and_samples(uint8_t ***data, int *line, int channels, int samples, enum AVSampleFormat fmt, int align);
extern int diag_stock_av_samples_alloc_array_and_samples(uint8_t ***data, int *line, int channels, int samples, enum AVSampleFormat fmt, int align);
int __wrap_av_samples_alloc_array_and_samples(uint8_t ***data, int *line, int channels, int samples, enum AVSampleFormat fmt, int align) { if(trace) calls[11]++;return mask & 4 ? diag_stock_av_samples_alloc_array_and_samples(data, line, channels, samples, fmt, align) : __real_av_samples_alloc_array_and_samples(data, line, channels, samples, fmt, align); }
extern int __real_av_samples_copy(uint8_t *const *dst, uint8_t *const *src, int od, int os, int samples, int channels, enum AVSampleFormat fmt);
extern int diag_stock_av_samples_copy(uint8_t *const *dst, uint8_t *const *src, int od, int os, int samples, int channels, enum AVSampleFormat fmt);
int __wrap_av_samples_copy(uint8_t *const *dst, uint8_t *const *src, int od, int os, int samples, int channels, enum AVSampleFormat fmt) { if(trace) calls[12]++;return mask & 8 ? diag_stock_av_samples_copy(dst, src, od, os, samples, channels, fmt) : __real_av_samples_copy(dst, src, od, os, samples, channels, fmt); }
extern int __real_av_samples_set_silence(uint8_t *const *dst, int offset, int samples, int channels, enum AVSampleFormat fmt);
extern int diag_stock_av_samples_set_silence(uint8_t *const *dst, int offset, int samples, int channels, enum AVSampleFormat fmt);
int __wrap_av_samples_set_silence(uint8_t *const *dst, int offset, int samples, int channels, enum AVSampleFormat fmt) { if(trace) calls[13]++;return mask & 8 ? diag_stock_av_samples_set_silence(dst, offset, samples, channels, fmt) : __real_av_samples_set_silence(dst, offset, samples, channels, fmt); }
