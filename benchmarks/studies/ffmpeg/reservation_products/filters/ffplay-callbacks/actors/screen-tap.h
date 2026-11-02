/* Direct actor only. A real SDL window exposes when FFplay publishes its dimensions. */
struct ScreenTap {
    const int *width, *height;
    void *state;
    void (*after_position)(void *);
    void (*after_clear)(void *);
};
