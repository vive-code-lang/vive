/* Count backing allocations and inject a denial at the selected request. */
#ifndef CHOICE_MAX_BLOCKS
#define CHOICE_MAX_BLOCKS 2
#endif

static int denied, attempts, frees;
static unsigned free_order;
static size_t requested[CHOICE_MAX_BLOCKS];
static void *blocks[CHOICE_MAX_BLOCKS];

#ifndef CONTROL
static void *choice_allocate(void *old, size_t bytes) {
    ec_require(!old && attempts < CHOICE_MAX_BLOCKS);
    int i = attempts++;
    requested[i] = bytes;
    if (i == denied) return NULL;
    blocks[i] = malloc(bytes);
    ec_require(blocks[i] != NULL);
    return blocks[i];
}

static void choice_free(void *ptr) {
    if (!ptr) return;
    int i = 0;
    while (i < attempts && blocks[i] != ptr) ++i;
    ec_require(i < attempts);
    free_order = 10 * free_order + (unsigned)i + 1;
    blocks[i] = NULL;
    ++frees;
    free(ptr);
}

#define VV_REALLOC choice_allocate
#define VV_FREE choice_free
#endif
