#include <stddef.h>
#include <stdint.h>
#ifdef __cplusplus
extern "C" {
#endif
void clock_begin(void);
void clock_end(void);
void verify_words(const uint64_t *data, size_t length, uint64_t calls);
void compare_one(size_t n, unsigned shape, unsigned method);
uint64_t stock_entry(size_t n, unsigned shape, unsigned method);
#ifdef __cplusplus
}
#endif
