# Сборка контракта и проверка пакета

Из корня проекта запусти три команды. Для первого запуска нужны Python 3.11+ и Lean с Lake из [lean-toolchain](../lean-toolchain).

```sh
python3 scripts/fem.py explain examples/checked/Square.fem
python3 scripts/fem.py build examples/checked/Square.fem .work/Square
python3 scripts/fem.py verify examples/checked/Square.fem .work/Square
```

`explain` показывает выбранный профиль и имена методов. Эта команда проверяет разбор исходника. Возможность собрать контракт и доказать его свойства подтверждает `build`.

`build` помещает пакет в новый каталог после проверки Lean. Укажи свободное имя каталога. В обычном пакете контракта смотри `creation.hex`, `runtime.hex`, `abi.json` и сертификат `.lean`. У каждого профиля свои дополнительные файлы и свои гарантии.

`verify` требует исходный файл из доверенного источника и существующий каталог. Передай утверждённый исходник отдельно, даже если в пакете есть копия. Разбор и повторная проверка привязаны к одним байтам. Изменение пробелов в `.fem` также требует нового сертификата.

## Свойство модели

```sh
python3 scripts/fem.py prove examples/auto/Product.fem --nondecreasing 'x * y' --out .work/PoolPolicy.lean
python3 scripts/fem.py build examples/auto/Product.fem .work/Pool
python3 scripts/fem.py prove examples/auto/Product.fem --nondecreasing 'x * y' --package .work/Pool
```

Первая команда проверяет формулу на модели DSL. Она принимает выражение над скалярными полями. При успехе `--out` сохраняет доказательство о модели. Последняя команда проверяет ту же формулу вместе с пакетом `auto` и переносит результат на конечные серии вызовов. Каждая проверка заново разбирает утверждённый текст. [Границы утверждения и тесты](../examples/auto/README.md).

## Выбор профиля

[Код выбора](Fem.lean) вызывает штатные парсеры Lean. Профиль определяется содержимым файла. Специализированные профили имеют приоритет. Можно закрепить ожидаемый выбор через `--engine checked`, `--engine solver`, `--engine prepared`, `--engine inventory`, `--engine ledger` или `--engine auto`. Несовпадение прерывает команду. При ошибке доказательства автоматического перехода на другой профиль нет.

| Профиль | Пример | Что он описывает |
| --- | --- | --- |
| checked | [Square](../examples/checked/Square.fem) | Одно арифметическое выражение с явными проверками промежуточных результатов |
| solver | [Root](../examples/checked/solvers/Root.fem) | Ограниченная итерация `iterate(v, 64, (v + n / v) / 2)` с проверкой каждого вычисления |
| prepared | [Reserve](../examples/checked/prepared/Reserve.fem) | Вычисление коэффициентов и начального значения через `let` перед ограниченной итерацией |
| inventory | [Inventory](../examples/inventory/Inventory.fem) | Именованные остатки, переводы и сохранение суммы |
| ledger | [Credits](../examples/ledgers/Credits.fem) | Балансы аккаунтов, выдача квот и начальное распределение |
| auto | [Reserve](../examples/auto/Reserve.fem) | Кандидат для общей компиляции методов над скалярным состоянием. Поддержка зависит от операций и доступных доказательств |

В профиле `solver` первый аргумент служит начальным приближением. Предел от 1 до 255 шагов задаётся в исходнике. Четвёртый аргумент `iterate` задаёт допустимое абсолютное изменение за шаг. По умолчанию это 1. В [Band](../examples/checked/solvers/Band.fem) допуск равен 513, в [Exact](../examples/checked/solvers/Exact.fem) равен нулю. Команда `explain` показывает оба параметра. Если разница между соседними значениями укладывается в допуск, метод досрочно возвращает новое значение. При исчерпании лимита возвращается последнее вычисленное значение. Сертификат проверяет исполнение этого правила, включая стоимость фактически пройденного пути. Для утверждений о точности приближения нужны отдельные доказательства.

Для плана связанных развёртываний явно укажи `--engine bundle`. Входом служит [JSON-план с путями к байтам](../FormalEVM/Proof/Bundle/README.md). Перед повторной проверкой нужны исходный план и файлы, на которые он ссылается. Сертификат связей удостоверяет адреса, развёртывание и указанные точки вызова. Спецификации поведения вызываемых контрактов проверяются отдельно.

```sh
python3 scripts/fem.py explain input.json --engine bundle
python3 scripts/fem.py build input.json .work/Release --engine bundle
python3 scripts/fem.py verify input.json .work/Release --engine bundle
```

Для проверки самого интерфейса доступен `python3 scripts/test_fem.py`. Можно ограничить запуск одним профилем, например `python3 scripts/test_fem.py --engine checked`.

Для быстрой проверки выбора профиля без генерации пакетов используй `python3 scripts/test_fem.py --explain-only`.
