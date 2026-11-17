# The stock x86 assembly uses FFmpeg's CPPFLAGS to select PIC addressing.
$(CHECK_BIN): $(CHECK_SOURCE) libavcodec/cabac.o libavutil/libavutil.a $(CHECK_LIB)
	$(CC) $(CPPFLAGS) $(CFLAGS) -ffunction-sections -fdata-sections -DHAVE_AV_CONFIG_H \
	  -I. -I"$(SRC_PATH)" -I"$(SRC_PATH)/libavcodec" $(CHECK_CPPFLAGS) -c "$<" -o "$@.o"
	$(CC) $(LDFLAGS) $(LDEXEFLAGS) "$@.o" libavcodec/cabac.o $(CHECK_LIB) \
	  libavutil/libavutil.a -lm -pthread $(CHECK_GC) -o "$@"
