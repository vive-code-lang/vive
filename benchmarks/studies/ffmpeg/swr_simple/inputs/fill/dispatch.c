#include <stdbool.h>
#include <stdint.h>
#include <stdlib.h>
static unsigned choice;
__attribute__((constructor)) static void choose(void) { const char *x=getenv("VIVE_SAMPLEFMT_FILL");choice=x&&*x=='1'; }
extern bool __real_vive_sample_paint(uint8_t *p, size_t len, uint64_t value, uint64_t *written);
extern bool simple_vive_sample_paint(uint8_t *p, size_t len, uint64_t value, uint64_t *written);
bool __wrap_vive_sample_paint(uint8_t *p, size_t len, uint64_t value, uint64_t *written) {return choice ? simple_vive_sample_paint(p,len,value,written) : __real_vive_sample_paint(p,len,value,written);}
extern bool __real_vive_sample_initialize(uint8_t *p, size_t len, uint64_t planes, uint64_t line, uint64_t active, uint64_t silence, uint64_t *written);
extern bool simple_vive_sample_initialize(uint8_t *p, size_t len, uint64_t planes, uint64_t line, uint64_t active, uint64_t silence, uint64_t *written);
bool __wrap_vive_sample_initialize(uint8_t *p, size_t len, uint64_t planes, uint64_t line, uint64_t active, uint64_t silence, uint64_t *written) {return choice ? simple_vive_sample_initialize(p,len,planes,line,active,silence,written) : __real_vive_sample_initialize(p,len,planes,line,active,silence,written);}
