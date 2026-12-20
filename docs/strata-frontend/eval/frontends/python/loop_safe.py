def main() -> None:
    i: int = 0
    total: int = 0
    while i < 10:
        total = total + 2
        i = i + 1
    assert total == 20, "sum of ten twos"

if __name__ == "__main__":
    main()
