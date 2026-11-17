# Compile a CPU-side callback against the same private headers and link set
# as the configured FFmpeg executable. The SDK supplies real structure types.
.PHONY: qsv-callback-probe
qsv-callback-probe: $(FF_DEP_LIBS)
	$(CC) $(CPPFLAGS) $(CFLAGS) -DHAVE_AV_CONFIG_H -DBUILDING_avcodec \
	    -DQSV_PROBE_CHECKED=$(QSV_CHECKED) -I. -I"$(SRC_PATH)" -I"$(SRC_PATH)/libavcodec" \
	    -I"$(QSV_SDK)" -I"$(QSV_TMP)" -I"$(QSV_LINK)" -c "$(QSV_SOURCE)" -o "$(QSV_TMP)/probe.o"
	$(call LINK,$(LDFLAGS) $(LDEXEFLAGS) -o "$(QSV_TMP)/probe" "$(QSV_TMP)/probe.o" $(QSV_ARCHIVE) $(FF_EXTRALIBS))
