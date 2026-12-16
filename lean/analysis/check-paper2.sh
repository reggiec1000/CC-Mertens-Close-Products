#!/bin/sh
# Check the companion paper and its application to the Mertens argument.
set -eu
here=$(cd "$(dirname "$0")" && pwd)
exec "$here/check.sh" --paper2 "$@"
