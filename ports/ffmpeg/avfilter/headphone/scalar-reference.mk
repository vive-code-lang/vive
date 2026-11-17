# Build an independent Clang scalar control for cross-channel NaN propagation.
.PHONY: rebuild-headphone-reference
libavfilter/af_headphone.o: CFLAGS += -fno-vectorize -fno-slp-vectorize
libavfilter/af_headphone.o: rebuild-headphone-reference
