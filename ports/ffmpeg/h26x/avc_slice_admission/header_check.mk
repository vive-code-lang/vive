.PHONY: avc-header-provider-libs
avc-header-provider-libs:
	@printf '%s\n' $(filter -lvive_%,$(EXTRALIBS-avcodec))

$(PROBE_OBJ): $(PROBE_SOURCE)
	$(CC) $(CPPFLAGS) $(CFLAGS) -DHAVE_AV_CONFIG_H -DPROBE_PREFIX=$(PROBE_PREFIX) -DPROBE_SURFACE=$(PROBE_SURFACE) -I. -I"$(SRC_PATH)" -I"$(SRC_PATH)/libavcodec" -c "$<" -o "$@"

$(CHECK_BIN): $(CHECK_SOURCE) $(CHECK_OBJECTS) $(CHECK_LIBS) $(FF_DEP_LIBS)
	$(CC) $(CPPFLAGS) $(CFLAGS) -DHAVE_AV_CONFIG_H -I. -I"$(SRC_PATH)" -c "$<" -o "$@.o"
	$(call LINK,$(LDFLAGS) $(LDEXEFLAGS) $(LD_O) "$@.o" $(CHECK_OBJECTS) $(CHECK_LIBS) $(FF_EXTRALIBS))
